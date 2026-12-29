module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.Preset

/-!
# Finalized-prefix family for historical-anchor transport

The finality companion supplies the finalized-prefix family or explicit evidence.

Source surplus reads the family only within one store.

It needs each receiver's own finalized checkpoint on the chain of its own justified checkpoint.

It also proves that the fallback to the finalized block stays on up-to-date honest heads.

It needs block agreement and finality reads across stores, or else evidence holds.
-/

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Honest justified epochs, realized and unrealized, stay within the horizon of store epochs. -/
public theorem Execution.justified_epoch_le_horizon {anchor : Store preset fork}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) {horizon : Epoch} {last : Nat}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last) :
    ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
      ((e.world k).state w).justifiedCheckpoint.epoch ≤ horizon ∧
        ((e.world k).state w).unrealizedJustifiedCheckpoint.epoch ≤ horizon := by
  intro w member k time
  have forward := e.forwardReachableWith
    (fun a ha => (anchored a ha) ▸ Store.ForwardReachableWith.anchor anchorStore) k w member
  obtain ⟨current, currentOk, _, _⟩ := forward.forwardReachable.slots_le_current
    slots (UInt64.le_of_eq anchorSlot)
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have current := forward.forwardReachable.justified_epoch_le_current sound slots
    (UInt64.le_of_eq anchorSlot) epochOk
  exact ⟨UInt64.le_trans current.1 (bounded w member k _ time epochOk),
    UInt64.le_trans current.2 (bounded w member k _ time epochOk)⟩

/-- Each honest store's justified checkpoint reads back its earlier finalized checkpoints.

Otherwise two runs from the anchor give direct-safety evidence.

That evidence is relative to the anchor, and its drift counts from the anchor.

With enough churn since the anchor, it holds with no accountable key. -/
public theorem Execution.finalizedFamily_or_historical_evidence {anchor : Store preset fork}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    {horizon : Epoch} {last : Nat}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    (absent : AnchorParentAbsent (e := e) last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    {u : ValidatorIndex} (honest : u ∈ J) {n : Nat} (inTime : (e.world n).time ≤ last) :
    (∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ last →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root) ∨
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  exact e.finalized_prefix_or_accountable anchorStore anchored parameters genesis pre
    anchorSlot boundary (e.anchor_stateRoot_nonzero anchorStore anchored roots honest inTime) absent
    (fun w member k time =>
      (e.justified_epoch_le_horizon anchorStore anchored sound anchorSlot slots bounded w member k
        time).1) early enough terminal

/-- Honest justified checkpoints agree at each epoch up to the horizon, or evidence holds. -/
public theorem Execution.selectedCheckpointsAgree_or_evidence {anchor : Store preset fork}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {horizon : Epoch} {last : Nat}
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    (absent : AnchorParentAbsent (e := e) last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last) :
    SelectedCheckpointsAgree (e := e) horizon last ∨
      -- Otherwise two honest stores hold different justified checkpoints of one epoch.
      --
      -- Runs from the anchor to held states of both have views that hold the two checkpoints.
      --
      -- That evidence is relative to the anchor, and its drift counts from the anchor.
      --
      -- With enough churn since the anchor, it holds with no accountable key.
      CrossStoreJustifiedEvidence (e := e) pre last := by
  classical
  by_cases agree : SelectedCheckpointsAgree (e := e) horizon last
  · exact .inl agree
  simp only [SelectedCheckpointsAgree, not_forall] at agree
  obtain ⟨a, honestA, b, honestB, i, j, timeA, timeB, first, second, selectedFirst,
    selectedSecond, epoch, inHorizon, different⟩ := agree
  have nonzero := e.anchor_stateRoot_nonzero anchorStore anchored roots honestA timeA
  rcases e.justified_eq_or_accountable anchorStore anchored parameters genesis pre
      anchorSlot nonzero absent early enough terminal honestA honestB timeA timeB selectedFirst
      selectedSecond epoch inHorizon with same | evidence
  · exact absurd same different
  · exact .inr ⟨a, honestA, b, honestB, i, j, timeA, timeB, first, second, selectedFirst,
      selectedSecond, epoch, different, evidence⟩

/-- A held state's justified checkpoint reads every honest finalized checkpoint up to its epoch. -/
public theorem Execution.heldFinality_or_evidence {anchor : Store preset fork}
    {horizon : Epoch} {last : Nat} {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    (absent : AnchorParentAbsent (e := e) last)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (early : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last) :
    -- The held state is held by an honest store at an event by the time.
    --
    -- The finalized checkpoint is that of an honest store at an event by the time.
    --
    -- That store is the same one or another.
    (∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (st : BeaconState preset fork),
      ((e.world j).state b).blockStates[r]? = some st →
      -- The held state's realized justified checkpoint is after the anchor epoch.
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock st.currentJustifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root) ∨
    -- Otherwise runs from the anchor to held states of the two stores give direct-safety evidence.
    --
    -- That evidence is relative to the anchor, and its drift counts from the anchor.
    --
    -- With enough churn since the anchor, it holds with no accountable key.
    HeldStateFinalityEvidence (e := e) pre last := by
  classical
  by_cases family : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last →
      (e.world j).time ≤ last →
      ∀ (r : Root) (st : BeaconState preset fork),
      ((e.world j).state b).blockStates[r]? = some st →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock st.currentJustifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root
  · exact .inl family
  push Not at family
  obtain ⟨a, honestA, b, honestB, i, j, timeA, timeB, r, st, held, after, ordered, failed⟩ :=
    family
  -- The held state's justified epoch is at most its previous epoch, so within the horizon.
  have inHorizon : st.currentJustifiedCheckpoint.epoch ≤ horizon := by
    have forward := e.forwardReachableWith
      (fun w hw => (anchored w hw) ▸ Store.ForwardReachableWith.anchor anchorStore) j b honestB
    obtain ⟨current, currentOk, _, _⟩ := forward.forwardReachable.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    have epochOk : ((e.world j).state b).getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset current) := by
      simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
    exact UInt64.le_trans
      (UInt64.le_trans ((forward.reachable.ordered sound).2 held).settled
        (getPreviousEpoch_le _))
      (UInt64.le_trans (forward.forwardReachable.blockState_epoch_le_current slots
        (UInt64.le_of_eq anchorSlot) epochOk r st held)
        (bounded b honestB j _ timeB epochOk))
  have result := e.held_finalized_read_or_accountable anchorStore anchored parameters genesis pre
    anchorSlot boundary (e.anchor_stateRoot_nonzero anchorStore anchored roots honestA timeA)
    absent early enough terminal honestA honestB timeA timeB held after ordered inHorizon
  exact .inr ⟨a, honestA, b, honestB, i, j, timeA, timeB, result.resolve_left failed⟩

/-- Each honest finalized checkpoint is on every honest justified chain at its epoch or later.

That chain is of the realized or the unrealized justified checkpoint. -/
public theorem Execution.crossStoreFinality_or_evidence {anchor : Store preset fork}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    {horizon : Epoch} {last : Nat}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    (absent : AnchorParentAbsent (e := e) last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last) :
    -- The two stores may be the same or different, at any events by the time.
    (∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ second : Checkpoint, (second = ((e.world j).state b).justifiedCheckpoint ∨
        second = ((e.world j).state b).unrealizedJustifiedCheckpoint) →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch →
      ((e.world j).state b).getCheckpointBlock second.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root) ∨
    -- Otherwise two runs from the anchor give direct-safety evidence.
    --
    -- The runs end at held states of the two stores.
    --
    -- That evidence is relative to the anchor, and its drift counts from the anchor.
    --
    -- With enough churn since the anchor, it holds with no accountable key.
    CrossStoreDirectSafetyEvidence (e := e) pre last := by
  classical
  by_cases family : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last →
      (e.world j).time ≤ last →
      ∀ second : Checkpoint, (second = ((e.world j).state b).justifiedCheckpoint ∨
        second = ((e.world j).state b).unrealizedJustifiedCheckpoint) →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch →
      ((e.world j).state b).getCheckpointBlock second.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root
  · exact .inl family
  push Not at family
  obtain ⟨a, honestA, b, honestB, i, j, timeA, timeB, second, selected, ordered, failed⟩ := family
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- Both justified epochs of the second store are within the horizon.
  have inHorizon : second.epoch ≤ horizon := by
    have within := e.justified_epoch_le_horizon anchorStore anchored sound anchorSlot slots
      bounded b honestB j timeB
    rcases selected with rfl | rfl
    · exact within.1
    · exact within.2
  have result := e.finalized_read_or_accountable anchorStore anchored parameters genesis pre
    anchorSlot boundary (e.anchor_stateRoot_nonzero anchorStore anchored roots honestA timeA)
    absent early enough terminal honestA honestB timeA timeB selected inHorizon ordered
  exact .inr ⟨a, honestA, b, honestB, i, j, timeA, timeB, second, selected,
    result.resolve_left failed⟩

/-- A block and state an honest sender holds reach each up-to-date honest receiver a delay later.

The delay runs from `GST` and from an event since which the sender adds no block.

Both reads are by `last`.

The sender reads the receiver's finalized checkpoint at the block. -/
public theorem Execution.carrier_delivered {GST Δ : ℕ} {anchor : Store preset fork} {last : ℕ}
    -- The execution is partially synchronous, with stabilisation time `GST` and delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of historical roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Through `last`, a block held `Δ` before, which passes its checks, passes the block handler.
    (admitted : BlocksAdmitted e GST Δ last)
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    {u w : ValidatorIndex}
    -- The sender `u` and the receiver `w` are honest.
    (sender : u ∈ J) (receiver : w ∈ J) {m n k : ℕ}
    -- The sender holds at event `n` the blocks it held at event `m`.
    (quiet : ((e.world n).state u).blocks = ((e.world m).state u).blocks)
    -- The time of event `n` is at most `last`.
    (nBound : (e.world n).time ≤ last)
    -- The time of event `k` is at least `Δ` past the later of `GST` and the time of event `m`.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time)
    -- The time of event `k` is at most `last`.
    (bounded : (e.world k).time ≤ last)
    -- The receiver's store at event `k` is up to date.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The sender holds `block` at `root` at event `n`.
    (known : ((e.world n).state u).blocks[root]? = some block)
    -- It holds `state` for that block.
    (stored : ((e.world n).state u).blockStates[root]? = some state)
    -- From `root`, the sender reads the receiver's finalized checkpoint.
    (final : ((e.world n).state u).getCheckpointBlock root
      ((e.world k).state w).finalizedCheckpoint.epoch =
        .ok ((e.world k).state w).finalizedCheckpoint.root) :
    -- The receiver holds the block and its state at event `k`.
    ((e.world k).state w).blocks[root]? = some block ∧
      ((e.world k).state w).blockStates[root]? = some state := by
  have reachedW := e.reachable (fun x hx => (start x hx).symm ▸ Store.Reachable.anchor anchored)
    k w receiver
  -- The receiver holds its finalized block, as the anchor state's root is not zero.
  have finalizedKnown := reachedW.finalized_known sound (UInt64.le_of_eq anchorSlot) positive
    window (e.anchor_stateRoot_nonzero anchored start nonzero receiver bounded)
  rcases e.blocks_of_partiallySynchronous sync admitted anchored sender receiver (start u sender)
      (start w receiver) late bounded upToDate finalizedKnown (quiet ▸ known)
      (Store.getCheckpointBlock_of_blocks (fun found => quiet ▸ found) final) with
    ⟨held, -⟩ | ⟨a, ha, b, hb, i, j, hi, hj, _, ⟨r, left, right⟩, found⟩
  · -- The receiver's state for the block is the sender's.
    obtain ⟨post, postFound, -, -⟩ := reachedW.blockStatesFromParents held
    have same := e.blockStates_eq anchored (start u sender) (start w receiver)
      (agree u sender w receiver n k nBound bounded) stored postFound
    subst post
    exact ⟨held, postFound⟩
  · obtain ⟨leftFound, rightFound, different⟩ := Store.findBlockCollision_held found
    exact absurd (agree a ha b hb i j hi hj r left right leftFound rightFound) different

/-- The state or block that gives a quiet sender's checkpoint reaches an up-to-date receiver.

The receiver reads a delay later, and its finalized epoch is below the checkpoint's. -/
private theorem Execution.origin_delivered {GST Δ : ℕ} {anchor : Store preset fork} {last : ℕ}
    -- The execution is partially synchronous, with stabilisation time `GST` and delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of historical roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Through `last`, a block held `Δ` before, which passes its checks, passes the block handler.
    (admitted : BlocksAdmitted e GST Δ last)
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    {field : BeaconState preset fork → Checkpoint}
    -- The field reads one of the three checkpoints of a state.
    (member : ∀ state, field state ∈ [state.currentJustifiedCheckpoint,
      state.previousJustifiedCheckpoint, state.finalizedCheckpoint])
    {u w : ValidatorIndex}
    -- The sender `u` and the receiver `w` are honest.
    (sender : u ∈ J) (receiver : w ∈ J) {m n k : ℕ}
    -- The sender holds at event `n` the blocks it held at event `m`.
    (quiet : ((e.world n).state u).blocks = ((e.world m).state u).blocks)
    -- The time of event `n` is at most `last`.
    (inTime : (e.world n).time ≤ last)
    -- The time of event `k` is at least `Δ` past the later of `GST` and the time of event `m`.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time)
    -- The time of event `k` is at most `last`.
    (bounded : (e.world k).time ≤ last)
    -- The receiver's store at event `k` is up to date.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {bound : Epoch → Prop} {checkpoint : Checkpoint}
    -- The checkpoint is the anchor's: the anchor state's epoch and the anchor block's root.
    (origin : (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
        checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
      -- Or it is the field of a state the sender holds.
      (∃ (root : Root) (state : BeaconState preset fork),
        ((e.world n).state u).blockStates[root]? = some state ∧ checkpoint = field state) ∨
      -- Or it is that field after justification and finalization on a held block's state.
      ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
        ((e.world n).state u).blocks[root]? = some block ∧
        ((e.world n).state u).blockStates[root]? = some state ∧
        processJustificationAndFinalization state = .ok pulled ∧
        checkpoint = field pulled ∧ bound (computeEpochAtSlot preset block.slot))
    -- The receiver's finalized epoch is before the checkpoint's epoch.
    (below : ((e.world k).state w).finalizedCheckpoint.epoch < checkpoint.epoch)
    -- In the sender's store, the checkpoint's root reads the receiver's finalized checkpoint.
    (final : ((e.world n).state u).getCheckpointBlock checkpoint.root
      ((e.world k).state w).finalizedCheckpoint.epoch =
        .ok ((e.world k).state w).finalizedCheckpoint.root) :
    -- The receiver holds the state that gives the checkpoint.
    (∃ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state ∧ checkpoint = field state) ∨
    -- Or it holds the block and the state whose pull-up gives it.
    ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
      ((e.world k).state w).blocks[root]? = some block ∧
      ((e.world k).state w).blockStates[root]? = some state ∧
      processJustificationAndFinalization state = .ok pulled ∧
      checkpoint = field pulled ∧ bound (computeEpochAtSlot preset block.slot) := by
  have reached (v : ValidatorIndex) (honest : v ∈ J) (i : ℕ) :=
    e.reachable (fun x hx => (start x hx).symm ▸ Store.Reachable.anchor anchored) i v honest
  have reachedU := reached u sender n
  have reachedW := reached w receiver k
  have aligned : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorSlot
  have later : getCurrentEpoch anchorState < checkpoint.epoch :=
    UInt64.lt_of_le_of_lt reachedW.anchor_le_finalized below
  have notZero := anchorState_hash_nonzero anchored start nonzero sender inTime
  -- A held block that reads the checkpoint reaches the receiver, with the sender's state.
  have carry {root : Root} {state : BeaconState preset fork} {block : BeaconBlock preset fork}
      (known : ((e.world n).state u).blocks[root]? = some block)
      (stored : ((e.world n).state u).blockStates[root]? = some state)
      (read : ((e.world n).state u).getCheckpointBlock root checkpoint.epoch =
        .ok checkpoint.root) :=
    e.carrier_delivered sync positive window admitted anchored sound anchorSlot start nonzero
      agree sender receiver quiet inTime late bounded upToDate known stored
      ((Store.getCheckpointBlock_trans read (UInt64.le_of_lt below)).trans final)
  rcases origin with ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same] at later
    exact (UInt64.lt_irrefl _ later).elim
  · obtain ⟨block, known⟩ := reachedU.known_of_blockState stored
    have read := (reachedU.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inl (same ▸ member state)) later).resolve_right notZero
    exact .inl ⟨root, state, (carry known stored read.1).2, same⟩
  · have read := (reachedU.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inr ⟨pulled, run, same ▸ member pulled⟩) later).resolve_right notZero
    obtain ⟨blockHeld, stateHeld⟩ := carry known stored read.1
    exact .inr ⟨root, block, state, pulled, blockHeld, stateHeld, run, same, earlier⟩

/-- An honest sender's checkpoint epoch is at most a later up-to-date receiver's justified epoch.

At its read, the sender holds the blocks it held a delay before the receiver reads. -/
public theorem Execution.held_epoch_le_justified_of_late {GST Δ : ℕ}
    {anchor : Store preset fork} {last : ℕ}
    -- The execution is partially synchronous, with stabilisation time `GST` and delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of historical roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Through `last`, a block held `Δ` before, which passes its checks, passes the block handler.
    (admitted : BlocksAdmitted e GST Δ last)
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    {u w : ValidatorIndex}
    -- The sender `u` is honest.
    (sender : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {m n k : ℕ}
    -- The sender holds at event `n` the blocks it held at event `m`.
    (quiet : ((e.world n).state u).blocks = ((e.world m).state u).blocks)
    -- The time of event `n` is at most `last`.
    (inTime : (e.world n).time ≤ last)
    -- The time of event `k` is at least `Δ` past the later of `GST` and the time of event `m`.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time)
    -- The time of event `k` is at most `last`.
    (bounded : (e.world k).time ≤ last)
    -- The receiver's store at event `k` is up to date.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {receiverSlot : Slot}
    -- The current slot of the receiver's store at event `k` is `receiverSlot`.
    (receiverSlotOk : ((e.world k).state w).getCurrentSlot config = .ok receiverSlot)
    {checkpoint : Checkpoint}
    -- The checkpoint is the anchor's: the anchor state's epoch and the anchor block's root.
    (origin : (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
        checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
      -- Or it is the current justified checkpoint of a state the sender holds.
      (∃ (root : Root) (state : BeaconState preset fork),
        ((e.world n).state u).blockStates[root]? = some state ∧
        checkpoint = state.currentJustifiedCheckpoint) ∨
      -- Or it is that checkpoint after justification and finalization on a held block's state.
      ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
        ((e.world n).state u).blocks[root]? = some block ∧
        ((e.world n).state u).blockStates[root]? = some state ∧
        processJustificationAndFinalization state = .ok pulled ∧
        checkpoint = pulled.currentJustifiedCheckpoint ∧
        -- That block is of an epoch before the receiver's current epoch.
        computeEpochAtSlot preset block.slot < computeEpochAtSlot preset receiverSlot)
    -- In the sender's store, the checkpoint's root reads the receiver's older finalized one.
    (final : ((e.world k).state w).finalizedCheckpoint.epoch < checkpoint.epoch →
      ((e.world n).state u).getCheckpointBlock checkpoint.root
        ((e.world k).state w).finalizedCheckpoint.epoch =
          .ok ((e.world k).state w).finalizedCheckpoint.root) :
    -- The checkpoint's epoch is at most the receiver's justified epoch at event `k`.
    checkpoint.epoch ≤ ((e.world k).state w).justifiedCheckpoint.epoch := by
  have forward := e.forwardReachable
    (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored) k w receiver
  -- The receiver may have finalized the epoch already.
  by_cases covered : checkpoint.epoch ≤ ((e.world k).state w).finalizedCheckpoint.epoch
  · exact UInt64.le_trans covered (forward.reachable.finalized_le_justified sound)
  have below := UInt64.not_le.mp covered
  -- The state or block behind the checkpoint reaches the receiver.
  rcases e.origin_delivered (field := (·.currentJustifiedCheckpoint))
      (bound := (· < computeEpochAtSlot preset receiverSlot)) sync positive window admitted
      anchored sound anchorSlot start nonzero agree (fun _ => by simp) sender receiver quiet
      inTime late bounded upToDate origin below (final below) with
    ⟨root, state, held, same⟩ | ⟨root, block, state, pulled, known, held, run, same, earlier⟩
  · rw [same]
    exact forward.reachable.justified_le_of_blockState sound held
  · rw [same]
    exact forward.justified_le_of_pulledUp sound positive slots receiverSlotOk known held run
      earlier

/-- An honest sender's checkpoint epoch is at most a later up-to-date receiver's finalized epoch.

At its read, the sender holds the blocks it held a delay before the receiver reads. -/
public theorem Execution.held_epoch_le_finalized_of_late {GST Δ : ℕ}
    {anchor : Store preset fork} {last : ℕ}
    -- The execution is partially synchronous, with stabilisation time `GST` and delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- The buffer of historical roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Through `last`, a block held `Δ` before, which passes its checks, passes the block handler.
    (admitted : BlocksAdmitted e GST Δ last)
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    {u w : ValidatorIndex}
    -- The sender `u` is honest.
    (sender : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {m n k : ℕ}
    -- The sender holds at event `n` the blocks it held at event `m`.
    (quiet : ((e.world n).state u).blocks = ((e.world m).state u).blocks)
    -- The time of event `n` is at most `last`.
    (inTime : (e.world n).time ≤ last)
    -- The time of event `k` is at least `Δ` past the later of `GST` and the time of event `m`.
    (late : max (e.world m).time GST + Δ ≤ (e.world k).time)
    -- The time of event `k` is at most `last`.
    (bounded : (e.world k).time ≤ last)
    -- The receiver's store at event `k` is up to date.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {receiverSlot : Slot}
    -- The current slot of the receiver's store at event `k` is `receiverSlot`.
    (receiverSlotOk : ((e.world k).state w).getCurrentSlot config = .ok receiverSlot)
    {checkpoint : Checkpoint}
    -- The checkpoint is the anchor's: the anchor state's epoch and the anchor block's root.
    (origin : (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
        checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
      -- Or it is the finalized checkpoint of a state the sender holds.
      (∃ (root : Root) (state : BeaconState preset fork),
        ((e.world n).state u).blockStates[root]? = some state ∧
        checkpoint = state.finalizedCheckpoint) ∨
      -- Or it is that checkpoint after justification and finalization on a held block's state.
      ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
        ((e.world n).state u).blocks[root]? = some block ∧
        ((e.world n).state u).blockStates[root]? = some state ∧
        processJustificationAndFinalization state = .ok pulled ∧
        checkpoint = pulled.finalizedCheckpoint ∧
        -- That block is of an epoch before the receiver's current epoch.
        computeEpochAtSlot preset block.slot < computeEpochAtSlot preset receiverSlot)
    -- In the sender's store, the checkpoint's root reads the receiver's older finalized one.
    (final : ((e.world k).state w).finalizedCheckpoint.epoch < checkpoint.epoch →
      ((e.world n).state u).getCheckpointBlock checkpoint.root
        ((e.world k).state w).finalizedCheckpoint.epoch =
          .ok ((e.world k).state w).finalizedCheckpoint.root) :
    -- The checkpoint's epoch is at most the receiver's finalized epoch at event `k`.
    checkpoint.epoch ≤ ((e.world k).state w).finalizedCheckpoint.epoch := by
  have forward := e.forwardReachable
    (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored) k w receiver
  by_cases covered : checkpoint.epoch ≤ ((e.world k).state w).finalizedCheckpoint.epoch
  · exact covered
  have below := UInt64.not_le.mp covered
  -- The state or block behind the checkpoint reaches the receiver.
  rcases e.origin_delivered (field := (·.finalizedCheckpoint))
      (bound := (· < computeEpochAtSlot preset receiverSlot)) sync preset.slotsPerEpoch_toNat_pos
      window admitted
      anchored sound anchorSlot start nonzero agree (fun _ => by simp) sender receiver quiet
      inTime late bounded upToDate origin below (final below) with
    ⟨root, state, held, same⟩ | ⟨root, block, state, pulled, known, held, run, same, earlier⟩
  · rw [same]
    exact (forward.reachable.ordered_finalized sound).2 held
  · rw [same]
    exact forward.finalized_le_of_pulledUp sound receiverSlotOk known held run earlier

/-- An up-to-date honest receiver's justified epoch is at least an honest sender's finalized one. -/
private theorem Execution.finalized_epoch_le_justified_of_late {Δ : ℕ} {anchor : Store preset fork}
    {last : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of historical roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Through `last`, a block held `Δ` before, which passes its checks, passes the block handler.
    (admitted : BlocksAdmitted e 0 Δ last)
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Through `last`, a justified root reads each honest finalized checkpoint of no later epoch.
    (crossFinal : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤
        ((e.world j).state b).justifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock ((e.world j).state b).justifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    {u w : ValidatorIndex}
    -- The sender `u` is honest.
    (sender : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {n k : ℕ}
    -- The time of event `k` is at least `Δ` after the time of event `n`.
    (late : (e.world n).time + Δ ≤ (e.world k).time)
    -- The time of event `k` is at most `last`.
    (bounded : (e.world k).time ≤ last)
    -- The receiver's store at event `k` is up to date.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w)) :
    -- The sender's finalized epoch at event `n` is at most the receiver's justified epoch at `k`.
    ((e.world n).state u).finalizedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := by
  have forward (v : ValidatorIndex) (honest : v ∈ J) (i : ℕ) :=
    e.forwardReachable (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored)
      i v honest
  have nBound : (e.world n).time ≤ last := by omega
  obtain ⟨currentU, currentUOk⟩ := (forward u sender n).exists_getCurrentSlot slots
  obtain ⟨currentW, currentWOk⟩ := (forward w receiver k).exists_getCurrentSlot slots
  -- The receiver's clock is at or after the sender's.
  have slotLe := e.currentSlot_le_of_time_le start sender receiver (by omega) upToDate
    currentUOk currentWOk
  have epochLe : computeEpochAtSlot preset currentU ≤ computeEpochAtSlot preset currentW :=
    UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe))
  -- The sender's finalized epoch is at most its justified one, which reaches the receiver.
  refine UInt64.le_trans ((forward u sender n).reachable.finalized_le_justified sound)
    (e.held_epoch_le_justified_of_late sync slots positive window admitted anchored sound
      anchorSlot start nonzero agree sender receiver rfl nBound (by simpa using late) bounded
      upToDate currentWOk ?_ ?_)
  · rcases (forward u sender n).justified_origins_epoch positive slots currentUOk with
      anchorCase | stateCase | ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
    · exact .inl anchorCase
    · exact .inr (.inl stateCase)
    · exact .inr (.inr ⟨root, block, state, pulled, known, stored, run, same,
        UInt64.lt_of_lt_of_le earlier epochLe⟩)
  · -- The sender reads the receiver's older finalized checkpoint at its justified root.
    intro older
    exact crossFinal w receiver u sender k n bounded nBound (UInt64.le_of_lt older)

/-- An up-to-date honest receiver's justified epoch is at least an honest sender's pending one.

The receiver's event is at least a delay after the sender's, and by `last`.

The receiver is in a later epoch than the sender.

In the sender's store, the pending root reads the receiver's finalized checkpoint, when older. -/
public theorem Execution.unrealized_epoch_le_justified_of_late {Δ : ℕ}
    {anchor : Store preset fork} {last : ℕ}
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (admitted : BlocksAdmitted e 0 Δ last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (start : ∀ w ∈ J, e.start w = anchor) (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    {u w : ValidatorIndex} (sender : u ∈ J) (receiver : w ∈ J) {m k : ℕ}
    (late : (e.world m).time + Δ ≤ (e.world k).time) (bounded : (e.world k).time ≤ last)
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {senderSlot receiverSlot : Slot}
    (senderSlotOk : ((e.world m).state u).getCurrentSlot config = .ok senderSlot)
    (receiverSlotOk : ((e.world k).state w).getCurrentSlot config = .ok receiverSlot)
    (laterEpoch : computeEpochAtSlot preset senderSlot < computeEpochAtSlot preset receiverSlot)
    -- In the sender's store, the pending root reads the receiver's older finalized checkpoint.
    (final : ((e.world k).state w).finalizedCheckpoint.epoch <
        ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch →
      ((e.world m).state u).getCheckpointBlock
        ((e.world m).state u).unrealizedJustifiedCheckpoint.root
        ((e.world k).state w).finalizedCheckpoint.epoch =
          .ok ((e.world k).state w).finalizedCheckpoint.root) :
    ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := by
  have forward := e.forwardReachable
    (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored) m u sender
  refine e.held_epoch_le_justified_of_late sync slots positive window admitted anchored sound
    anchorSlot start nonzero agree sender receiver rfl (by omega) (by simpa using late) bounded
    upToDate receiverSlotOk ?_ final
  -- The pending checkpoint comes from the anchor, a held state, or a held block's pull-up.
  rcases forward.unrealizedJustified_origins_epoch positive slots senderSlotOk with
    anchorCase | stateCase | ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · exact .inl anchorCase
  · exact .inr (.inl stateCase)
  · -- The block is of the sender's epoch or earlier, so before the receiver's epoch.
    exact .inr (.inr ⟨root, block, state, pulled, known, stored, run, same,
      UInt64.lt_of_le_of_lt earlier laterEpoch⟩)

/-- With agreement and finality reads, an honest caller's finalized root is on later honest heads.

Those heads are up to date, from the next slot's start through `last`. -/
public theorem Execution.finalized_ancestor_of_heads {Δ last : ℕ} {anchor : Store preset fork}
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (admitted : BlocksAdmitted e 0 Δ last) (fits : DelayFits fork config genesisTimeMs Δ)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (start : ∀ w ∈ J, e.start w = anchor) (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Through `last`, a justified root reads each honest finalized checkpoint of no later epoch.
    (crossFinal : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤
        ((e.world j).state b).justifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock ((e.world j).state b).justifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    {s next : Slot} {begin following : UInt64}
    -- The caller's event is at the computed start of slot `s`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs s = .ok begin)
    (atStart : (e.world n).time = begin.toNat) (nextOk : addChecked s 1 = .ok next)
    -- The receiver's event is from the start of the next slot through `last`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (afterNext : following.toNat ≤ (e.world k).time) (byLast : (e.world k).time ≤ last)
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {head : ForkChoiceNode} (headOk : ((e.world k).state w).getHead config = .ok head) :
    ((e.world k).state w).isAncestor head
        { root := ((e.world n).state u).finalizedCheckpoint.root } = .ok true := by
  -- The caller is at its slot start, a delay before the next slot's start.
  obtain ⟨due, dueOk⟩ := fits.1
  have fit := fits.2 s next begin due following nextOk beginOk dueOk followingOk
  have late : (e.world n).time + Δ ≤ (e.world k).time := by omega
  have nBound : (e.world n).time ≤ last := by omega
  -- The receiver has justified the caller's finalized epoch.
  have le := Execution.finalized_epoch_le_justified_of_late sync slots positive window admitted
    anchored sound anchorSlot start roots agree crossFinal caller receiver late byLast ready
  -- The receiver reads that finality below its justified root, which its head descends from.
  have read := crossFinal u caller w receiver n k nBound byLast le
  obtain ⟨-, finalBlock, -, finalFound, -, below⟩ := Store.isAncestor_of_getCheckpointBlock read
  have headDescends := Store.isAncestor_getHead headOk
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.held_of_isAncestor headDescends
  exact Store.isAncestor_trans justifiedFound finalFound headDescends below

/-- From the next slot, up-to-date honest heads descend from an honest caller's finalized root.

Otherwise two honest stores collide, or cross-store direct-safety evidence holds.

That evidence counts drift from the anchor, so enough churn since then makes it hold. -/
public theorem Execution.finalized_ancestor_of_heads_or_evidence
    {Δ last : ℕ} {anchor : Store preset fork} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- The anchor state is reached by a run from genesis.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    (parameters : DirectSafety.Parameters preset) (sync : e.Synchronous Δ)
    (admitted : BlocksAdmitted e 0 Δ last) (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores start from the anchor, whose block and state share a slot that starts an epoch.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon and hold nonzero state roots.
    --
    -- They lack the anchor's parent, hold states before the next fork and meet both stake floors.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (roots : HeldBlockStateRootsNonzero (e := e) last) (absent : AnchorParentAbsent (e := e) last)
    (early : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    {s next : Slot} {begin following : UInt64}
    -- The caller's event is at the computed start of slot `s`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs s = .ok begin)
    (atStart : (e.world n).time = begin.toNat) (nextOk : addChecked s 1 = .ok next)
    -- The receiver's event is from the start of the next slot through `last`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (afterNext : following.toNat ≤ (e.world k).time) (byLast : (e.world k).time ≤ last)
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    {head : ForkChoiceNode} (headOk : ((e.world k).state w).getHead config = .ok head) :
    ((e.world k).state w).isAncestor head
        { root := ((e.world n).state u).finalizedCheckpoint.root } = .ok true ∨
      HonestCollision (e := e) last ∨ CrossStoreDirectSafetyEvidence (e := e) pre last := by
  have sound := (DirectSafety.run_justified_separated pre genesis).1
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  -- Honest stores agree on blocks and read finality across stores, unless evidence holds.
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases e.crossStoreFinality_or_evidence anchored start anchorSlot boundary slots bounded roots
      absent parameters genesis pre early enough terminal with crossFinal | direct
  swap
  · exact .inr (.inr direct)
  exact .inl (e.finalized_ancestor_of_heads sync slots positive window admitted fits anchored sound
    anchorSlot start roots agree
    (fun a ha b hb i j ti tj => crossFinal a ha b hb i j ti tj _ (.inl rfl)) caller receiver
    beginOk atStart nextOk followingOk
    afterNext byLast ready headOk)

end EthLib.Consensus.Models.Network
