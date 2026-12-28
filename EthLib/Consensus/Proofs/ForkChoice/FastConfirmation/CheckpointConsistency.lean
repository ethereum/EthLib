module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedRoot
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetVotes
public import EthLib.Consensus.Proofs.DirectSafety.Execution
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Checkpoint consistency of a fast-confirmation call

A call of the fast confirmation rule counts honest voters for its current target.

So an honest store's justified checkpoint of the call's epoch or earlier meets the confirmed root.

One of the two descends from the other, while honest heads descend from the root.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An honest set of a call's voters pins the justified checkpoints of the call's epoch.

An honest set pins each justified checkpoint if 3 times its stake exceeds the total plus a reserve.

One of its members signed that checkpoint. -/
def JustifiedPinned (anchorEpoch : Epoch) (margin first last : ℕ) : Prop :=
  ∀ u ∈ J, ∀ n (head : Root) state total epoch (voters : Finset ValidatorIndex),
    (e.world n).time ≤ last →
    -- The call reads its fork-choice head.
    (∃ node, ((e.world n).state u).getHead config = .ok node ∧ node.root = head) →
    ((e.world n).state u).getPulledUpHeadState config head = .ok state →
    getTotalActiveBalance state = .ok total →
    ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
    -- The pin reserve reads the pulled-up head state and the state of the call's target block.
    --
    -- It also reads the state of that block's finalized checkpoint.
    --
    -- Before then, it reads the anchor state instead.
    ∀ (target : Checkpoint) (anc fin : BeaconState preset fork),
    ((e.world n).state u).getCurrentTarget config head = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    -- The set is active in the pulled-up head state.
    (∀ v ∈ voters, v ∈ J ∧ v ∈ activeVoters state) →
    -- In the pulled-up head state, `total + (margin + pinReserve) < 3 * stake` holds for the set.
    --
    -- So its stake exceeds a third of the sum of the total, the margin and the call's pin reserve.
    total.toNat + (margin + pinReserve config state anc fin) <
      3 * stake (fun v => balanceAt state v.toNat) voters →
    -- Take an up-to-date honest store in the interval.
    --
    -- Its justified checkpoint is of the call's epoch.
    ∀ w ∈ J, ∀ k (slot : Slot), first ≤ (e.world k).time → (e.world k).time ≤ last →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ((e.world k).state w).getCurrentSlot config = .ok slot →
      ((e.world k).state w).justifiedCheckpoint.epoch = epoch → anchorEpoch < epoch →
      -- If that epoch is after the anchor's, a member of the set signed the checkpoint.
      --
      -- It signed before the store's slot.
      (∃ v ∈ voters, ∃ i, (e.world i).time ≤ (e.world k).time ∧ ∃ m ∈ (e.world i).sent,
        ∃ data, (v, data) ∈ statements config checks anchorState anchorBlock m ∧
          data.target = ((e.world k).state w).justifiedCheckpoint ∧ data.slot < slot) ∨
        -- The reserve reads the call's blocks, so two honest stores may collide instead.
        HonestCollision (e := e) last

/-- The honest count of a call, with the call's pin reserve on top of `margin`.

The reserve reads the call's pulled-up head state and the state of its current target's block.

It also reads the state of that block's finalized checkpoint, or the anchor state before then. -/
def ReservedTargetVotes (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ (pulled anc fin : BeaconState preset fork) (target : Checkpoint),
    ((e.world n).state u).getPulledUpHeadState config head = .ok pulled →
    ((e.world n).state u).getCurrentTarget config head = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    HonestTargetVotes e (margin + pinReserve config pulled anc fin) u n head

/-- An earlier call checked the target of a block's epoch.

The checked-call headlines take the coverage of honest heads from the caller.

A run of calls derives it. -/
def TargetChecked (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ)
    (epoch : Epoch) (root : Root) (coveredUntil : ℕ) : Prop :=
  ∃ k ≤ n, ∃ origin,
    ((e.world n).state u).getBlockEpoch root = .ok epoch ∧
    ((e.world n).state u).getBlockEpoch origin = .ok epoch ∧
    -- The block descends from an origin of its epoch.
    ((e.world n).state u).isAncestor { root } { root := origin } = .ok true ∧
    -- The origin is the anchor root, or an earlier call's head descends from it.
    (origin = anchorRoot ∨ ∃ head,
      -- That call was up to date at a slot start of the epoch, with the reserved count.
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) ∧
      ((e.world k).state u).getCurrentStoreEpoch config = .ok epoch ∧
      ((e.world k).state u).getHead config = .ok head ∧
      -- It accepted the current-target test.
      ((e.world k).state u).willCurrentTargetBeJustified config head.root = .ok true ∧
      ((e.world k).state u).isAncestor { root := head.root } { root := origin } = .ok true ∧
      ReservedTargetVotes (e := e) margin u k head.root ∧
      ∃ slot begin, ((e.world k).state u).getCurrentSlot config = .ok slot ∧
        computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
        (e.world k).time = begin.toNat) ∧
    -- Honest heads descend from the origin from that call up to the covered time.
    HonestHeadsCover (e := e) origin (e.world k).time coveredUntil

/-- A target checked by an event stays checked at a later event of the caller. -/
theorem TargetChecked.of_le {margin : ℕ} {anchorRoot : Root} {u : ValidatorIndex} {m n : ℕ}
    {epoch : Epoch} {root : Root} {coveredUntil : ℕ} (le : m ≤ n)
    (checked : TargetChecked (e := e) margin anchorRoot u m epoch root coveredUntil) :
    TargetChecked (e := e) margin anchorRoot u n epoch root coveredUntil := by
  obtain ⟨k, kLe, origin, rootOk, originOk, below, checkedOrigin, covers⟩ := checked
  exact ⟨k, kLe.trans le, origin, e.getBlockEpoch_of_le le rootOk,
    e.getBlockEpoch_of_le le originOk, e.isAncestor_of_le le below, checkedOrigin, covers⟩

/-- The checkpoint inputs of one call of the rule that confirmed `root` from `start`.

The rule does not check the reserved count, the first-slot condition or the epoch bounds.

They are assumptions on the run. -/
def CallCheckpointInputs (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ)
    (fcr : FastConfirmationStore) (head : ForkChoiceNode) (start root : Root) : Prop :=
  -- The call accepted its checks.
  ((e.world n).state u).FastConfirmationChecked config fcr head.root start root ∧
  -- The root is on the head's chain.
  ((e.world n).state u).isAncestor { root := head.root } { root } = .ok true ∧
  -- Off the epoch's first slot, the call's count is reserved.
  (∀ slot, ((e.world n).state u).getCurrentSlot config = .ok slot →
    isStartSlotAtEpoch preset slot = .ok false →
      ReservedTargetVotes (e := e) margin u n head.root) ∧
  -- The start's epoch, if it is the call's, was checked by an earlier call.
  (∀ epoch, ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
    ((e.world n).state u).getBlockEpoch start = .ok epoch →
    TargetChecked (e := e) margin anchorRoot u n epoch start ((e.world n).time + 1)) ∧
  -- At the epoch's first slot, the root is of an earlier epoch.
  (∀ slot epoch rootEpoch, ((e.world n).state u).getCurrentSlot config = .ok slot →
    isStartSlotAtEpoch preset slot = .ok true →
    ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
    ((e.world n).state u).getBlockEpoch root = .ok rootEpoch → rootEpoch ≠ epoch) ∧
  -- The call's epoch is at least two and after the anchor's epoch.
  (∀ epoch, ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
    GENESIS_EPOCH + 1 < epoch ∧ getCurrentEpoch anchorState < epoch)

/-- A pinned justified checkpoint of the call's epoch is its target, or a voter signed it. -/
private theorem Execution.target_eq_or_unseen_signer
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    {anchorEpoch : Epoch} {margin first last : ℕ}
    -- An honest set of a call's voters pins the justified checkpoints of the call's epoch.
    (pins : JustifiedPinned (e := e) anchorEpoch margin first last)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- The call at event `n` is at time `last` or before.
    (nBound : (e.world n).time ≤ last)
    {head : Root} {state anc fin : BeaconState preset fork} {total : Gwei} {epoch : Epoch}
    {target : Checkpoint} {voters : Finset ValidatorIndex}
    {participants : Std.TreeSet ValidatorIndex}
    -- The caller's fork-choice head has the root `head`.
    (headOk : ∃ node, ((e.world n).state u).getHead config = .ok node ∧ node.root = head)
    -- The pulled-up state of `head` is computed as `state`.
    (stateOk : ((e.world n).state u).getPulledUpHeadState config head = .ok state)
    -- The total active balance of `state` reads as `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The caller's current epoch is `epoch`.
    (epochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch)
    -- The caller's current target in the chain of `head` is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The caller's store holds the state `anc` of the target's block.
    (ancOk : ((e.world n).state u).blockStates[target.root]? = some anc)
    -- If the finalized checkpoint of `anc` is after the anchor's epoch, `fin` is its stored state.
    (finRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin)
    -- Otherwise `fin` is the anchor state.
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState)
    -- The epoch `epoch` is after the epoch `anchorEpoch`.
    (afterAnchor : anchorEpoch < epoch)
    -- The target is of the epoch `epoch`.
    (targetEpoch : target.epoch = epoch)
    -- Each voter is honest and active in `state`.
    (members : ∀ v ∈ voters, v ∈ J ∧ v ∈ activeVoters state ∧
      -- Each signed the target by the call's time, or is outside `participants`.
      (SignsTarget e v target (e.world n).time ∨ v ∉ participants))
    -- The total plus the margin and the pin reserve is below three times the stake of the voters.
    (quorum : total.toNat + (margin + pinReserve config state anc fin) <
      3 * stake (fun v => balanceAt state v.toNat) voters)
    {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {slot : Slot}
    -- The receiver's event `k` is at time `first` or after.
    (kFirst : first ≤ (e.world k).time)
    -- The receiver's event `k` is at time `last` or before.
    (kLast : (e.world k).time ≤ last)
    -- The receiver's store is up to date then.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's current slot is `slot`.
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot)
    -- The receiver's justified checkpoint is of the epoch `epoch`.
    (justifiedEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = epoch) :
    -- The receiver's justified checkpoint is the call's target.
    (((e.world k).state w).justifiedCheckpoint = target ∨
      -- Or a sent message holds a vote `data` signed by a voter outside `participants`.
      ∃ v ∈ voters, v ∉ participants ∧ ∃ i, ∃ m ∈ (e.world i).sent, ∃ data,
        (v, data) ∈ statements config checks anchorState anchorBlock m ∧
        -- That vote has the receiver's justified checkpoint as its target.
        data.target = ((e.world k).state w).justifiedCheckpoint ∧
        -- Its slot is before the receiver's slot.
        data.slot < slot) ∨
      -- Or two honest stores collide on one root, by `last`.
      HonestCollision (e := e) last := by
  -- The pin gives a voter that signed the justified checkpoint.
  rcases pins u caller n head state total epoch voters nBound headOk stateOk totalOk epochOk target
      anc fin targetOk ancOk finRead finAnchor (fun v hv => ⟨(members v hv).1, (members v hv).2.1⟩)
      quorum w receiver k slot kFirst kLast upToDate slotOk justifiedEpoch afterAnchor with
    ⟨v, member, i, -, m, sent, data, signed, dataTarget, dataSlot⟩ | collision
  swap
  · exact .inr collision
  refine .inl ?_
  -- If that voter was counted for the target, it signed both.
  --
  -- Two honest votes of one target epoch carry one data, so the two checkpoints are one.
  rcases (members v member).2.2 with ⟨_, _, other, otherSent, otherData, otherSigned, otherTarget⟩ |
    unseen
  · have same := Execution.data_eq_of_signed_of_target_epoch slots sent otherSent signed
      otherSigned (members v member).1
      (by rw [dataTarget, otherTarget, justifiedEpoch, targetEpoch])
    exact .inl (dataTarget.symm.trans ((congrArg AttestationData.target same).trans otherTarget))
  · exact .inr ⟨v, member, unseen, i, m, sent, data, signed, dataTarget, dataSlot⟩


/-- Same-block agreement carries pending descent to a receiver that holds the descendant. -/
private theorem copy_ancestor {sender receiver : Store preset fork}
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The handlers build the sender from the anchor.
    (senderReached : Store.Reachable config anchorState anchorBlock sender)
    -- They build the receiver from the anchor too.
    (reached : Store.Reachable config anchorState anchorBlock receiver)
    -- A root that both stores hold names the same block in each.
    (same : ∀ (r : Root) (b c : BeaconBlock preset fork),
      sender.blocks[r]? = some b → receiver.blocks[r]? = some c → b = c)
    -- Two roots `a` and `b`, and a block.
    {a b : Root} {aBlock : BeaconBlock preset fork}
    -- The receiver holds a block at `a`.
    (aKnown : receiver.blocks[a]? = some aBlock)
    -- In the sender, the pending node of `a` descends from that of `b`.
    (above : sender.isAncestor { root := a } { root := b } = .ok true) :
    -- In the receiver, the pending node of `a` descends from that of `b` too.
    receiver.isAncestor { root := a } { root := b } = .ok true := by
  obtain ⟨block, held⟩ := Store.held_of_isAncestor above
  exact Store.isAncestor_of_same_blocks reached same held
    (senderReached.anchorSlot_le (UInt64.le_of_eq anchorSlot) held) ⟨aBlock, aKnown⟩ above

/-- A target read on a head above the root makes the checkpoint comparable with the root. -/
private theorem comparable_of_target_read {sender receiver : Store preset fork}
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The handlers build the sender from the anchor.
    (senderReached : Store.Reachable config anchorState anchorBlock sender)
    -- They build the receiver from the anchor too.
    (reached : Store.Reachable config anchorState anchorBlock receiver)
    -- A root that both stores hold names the same block in each.
    (same : ∀ (r : Root) (b c : BeaconBlock preset fork),
      sender.blocks[r]? = some b → receiver.blocks[r]? = some c → b = c)
    -- A head, a root, a checkpoint, and two blocks.
    {head root : Root} {checkpoint : Checkpoint}
    {rootBlock checkpointBlock : BeaconBlock preset fork}
    -- The receiver holds the block of the root.
    (known : receiver.blocks[root]? = some rootBlock)
    -- The receiver holds the block of the checkpoint.
    (checkpointKnown : receiver.blocks[checkpoint.root]? = some checkpointBlock)
    -- In the sender, the head descends from the root.
    (supports : sender.isAncestor { root := head } { root } = .ok true)
    -- In the sender, the block of the head's chain at the checkpoint's epoch is the checkpoint's.
    (read : sender.getCheckpointBlock head checkpoint.epoch = .ok checkpoint.root) :
    -- Either, in the receiver, the checkpoint's block descends from the root.
    receiver.isAncestor { root := checkpoint.root } { root } = .ok true ∨
      -- Or the root descends from the checkpoint's block.
      receiver.isAncestor { root } { root := checkpoint.root } = .ok true := by
  obtain ⟨_, block, _, held, _, targetAbove⟩ := Store.isAncestor_of_getCheckpointBlock read
  obtain ⟨rb, rk⟩ := Store.held_of_isAncestor supports
  rcases Store.comparable_of_ancestors held rk targetAbove supports with h | h
  · exact .inl (copy_ancestor anchorSlot senderReached reached same checkpointKnown h)
  · exact .inr (copy_ancestor anchorSlot senderReached reached same known h)

/-- The call's target block has a stored state (the anchor of the count's reserves). -/
private theorem exists_blockState_of_currentTarget {u : ValidatorIndex} {n : ℕ} {head : Root}
    {target : Checkpoint}
    (reachable : Store.Reachable config anchorState anchorBlock ((e.world n).state u))
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target) :
    ∃ anc : BeaconState preset fork,
      ((e.world n).state u).blockStates[target.root]? = some anc := by
  obtain ⟨epoch, checkpoint, _, read, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  obtain ⟨_, block, _, held, _, _⟩ := Store.isAncestor_of_getCheckpointBlock read
  obtain ⟨anc, stored, _⟩ := reachable.blockStatesFromParents held
  exact ⟨anc, stored⟩

/-- The state of a held block state's finalized checkpoint, once it is after the anchor epoch. -/
theorem Store.Reachable.finalizedState_of_blockState {store : Store preset fork}
    -- The store is reached from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- Every block held by the store has a nonzero state root.
    (nonzero : HeldStateRootsNonzero store)
    {root : Root} {anc : BeaconState preset fork}
    -- The store holds the state `anc` of the block at `root`.
    (ancOk : store.blockStates[root]? = some anc) :
    -- There is a state `fin`.
    ∃ fin : BeaconState preset fork,
      -- If the finalized epoch of `anc` is after the anchor's, `fin` is its stored state.
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        store.blockStates[anc.finalizedCheckpoint.root]? = some fin) ∧
      -- Otherwise the anchor state stands in for it as `fin`.
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) ∧
      -- The read below also needs that finalized checkpoint to be after the anchor's epoch.
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        -- The block of the state reads that finalized block at the checkpoint's epoch.
        store.getCheckpointBlock root anc.finalizedCheckpoint.epoch =
          .ok anc.finalizedCheckpoint.root) := by
  by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
  -- A finalized checkpoint of a held block state after the anchor epoch names a held block.
  · rcases reachable.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot)
        params.slots (by have := params.roots; omega) ancOk (.inl (by simp)) later with
      ⟨read, known⟩ | zero
    · rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
      obtain ⟨block, held⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨fin, stored, -⟩ := reachable.blockStatesFromParents held
      exact ⟨fin, fun _ => stored, fun le => absurd later (UInt64.not_lt.mpr le), fun _ => read⟩
    -- Its state root is nonzero, so the checkpoint is not the anchor's zero-root read.
    · obtain ⟨anchorKey, -, anchorFound⟩ := reachable.anchor_known
      rw [reachable.anchorState_root, Except.ok.injEq] at zero
      exact absurd zero (nonzero anchorKey anchorBlock anchorFound)
  · exact ⟨anchorState, fun lt => absurd lt later, fun _ => rfl, fun lt => absurd lt later⟩

/-- The reserved count is a count at the margin plus the call's pin reserve. -/
private theorem targetVotes_of_reserved {u : ValidatorIndex} {n margin : ℕ} {head : Root}
    -- The call of `u` at event `n`, with that head, has the reserved count at `margin`.
    (reserved : ReservedTargetVotes (e := e) margin u n head)
    -- Three states and a target.
    {pulled anc fin : BeaconState preset fork} {target : Checkpoint}
    -- The call reads its pulled-up head state `pulled`.
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok pulled)
    -- The call reads its current target.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The store holds the state `anc` of the target's block.
    (ancOk : ((e.world n).state u).blockStates[target.root]? = some anc)
    -- If the finalized checkpoint of `anc` is after the anchor's epoch, `fin` is its stored state.
    (finRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin)
    -- Otherwise `fin` is the anchor state.
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) :
    -- The call has the honest count at the margin plus the pin reserve of those three states.
    HonestTargetVotes e (margin + pinReserve config pulled anc fin) u n head := by
  intro state support target' slot epochStart lastSlot participants stateOk supportOk targetOk'
    slotOk startOk lastOk participantsOk
  cases Except.ok.inj (stateOk.symm.trans pulledOk)
  cases Except.ok.inj (targetOk'.symm.trans targetOk)
  obtain ⟨voters, members, bound⟩ := reserved pulled anc fin target pulledOk targetOk ancOk finRead
    finAnchor pulled support target slot epochStart lastSlot participants pulledOk supportOk
    targetOk slotOk startOk lastOk participantsOk
  exact ⟨voters, members, by omega⟩

/-- The call's count with its pin reserve, as one margin `M`. -/
private theorem pinned_count {u : ValidatorIndex} {n margin : ℕ} {head : Root}
    -- The handlers build the store of `u` at event `n` from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock ((e.world n).state u))
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- Every block of that store has a nonzero state root.
    (nonzero : HeldStateRootsNonzero ((e.world n).state u))
    -- The call with that head has the reserved count at `margin`.
    (reserved : ReservedTargetVotes (e := e) margin u n head) :
    -- Some `M` gives the honest count of the call, which holds vacuously when a read fails.
    ∃ M, HonestTargetVotes e M u n head ∧
      -- Take any three states and a target with the reads below.
      ∀ {pulled anc fin : BeaconState preset fork} {target : Checkpoint},
        -- The call reads its pulled-up head state `pulled`.
        ((e.world n).state u).getPulledUpHeadState config head = .ok pulled →
        -- The call reads its current target.
        ((e.world n).state u).getCurrentTarget config head = .ok target →
        -- The store holds the state `anc` of the target's block.
        ((e.world n).state u).blockStates[target.root]? = some anc →
        -- If the finalized checkpoint of `anc` is after the anchor's epoch, `fin` is its state.
        (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
          ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
        -- Otherwise `fin` is the anchor state.
        (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
        -- Then `M` is the margin plus the pin reserve of those three states.
        M = margin + pinReserve config pulled anc fin := by
  cases pulledOk : ((e.world n).state u).getPulledUpHeadState config head with
  | error _ =>
    refine ⟨0, fun _ _ _ _ _ _ _ stateOk => ?_, fun stateOk => ?_⟩ <;>
      simp only [pulledOk, reduceCtorEq] at stateOk
  | ok pulled =>
    cases targetOk : ((e.world n).state u).getCurrentTarget config head with
    | error _ =>
      refine ⟨0, fun _ _ _ _ _ _ _ _ _ targetOk' => ?_, fun _ targetOk' => ?_⟩ <;>
        simp only [targetOk, reduceCtorEq] at targetOk'
    | ok target =>
      obtain ⟨anc, ancOk⟩ := exists_blockState_of_currentTarget reachable targetOk
      obtain ⟨fin, finRead, finAnchor, -⟩ :=
        Store.Reachable.finalizedState_of_blockState reachable sound anchorSlot params nonzero ancOk
      refine ⟨margin + pinReserve config pulled anc fin,
        targetVotes_of_reserved reserved pulledOk targetOk ancOk finRead finAnchor, ?_⟩
      intro pulled' anc' fin' target' pulledOk' targetOk' ancOk' finRead' finAnchor'
      simp only [Except.ok.injEq] at pulledOk' targetOk'
      subst pulled' target'
      cases Option.some.inj (ancOk.symm.trans ancOk')
      by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
      · cases Option.some.inj ((finRead later).symm.trans (finRead' later))
        rfl
      · have le := UInt64.not_lt.mp later
        rw [finAnchor le, finAnchor' le]

/-- An honest duty for a checkpoint makes the checkpoint comparable with a covered root. -/
private theorem comparable_of_duty {anchor : Store preset fork}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from that store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Take a time bound `time` and an interval from `first` to `T`.
    {time first T : ℕ}
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- A root.
    {root : Root}
    -- Every up-to-date honest head descends from the root from `first` until before `T`.
    (covers : HonestHeadsCover (e := e) root first T)
    -- The interval ends by `time`.
    (high : T ≤ time)
    -- The signer `v` is honest.
    {v w : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `w` is honest, and the two are read at events `k'` and `k`.
    (receiver : w ∈ J) {k k' : ℕ}
    {data : AttestationData}
    -- At event `k'`, the signer may sign the vote `data` with its view and its store.
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world k').time ((e.world k').view v) ((e.world k').state v) data)
    -- That event is at or after `first`.
    (low : first ≤ (e.world k').time)
    -- It is before `T`.
    (lt : (e.world k').time < T)
    -- The receiver's event is by `time`.
    (kBound : (e.world k).time ≤ time)
    -- Take the blocks of the root and of the vote's target.
    {rootBlock checkpointBlock : BeaconBlock preset fork}
    -- The receiver's store holds the block of the root.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- It also holds the block of the vote's target.
    (checkpointKnown : ((e.world k).state w).blocks[data.target.root]? = some checkpointBlock) :
    -- Either, in the receiver's store, the target's block descends from the root.
    ((e.world k).state w).isAncestor { root := data.target.root } { root } = .ok true ∨
      -- Or the root descends from the target's block.
      ((e.world k).state w).isAncestor { root } { root := data.target.root } =
        .ok true := by
  have k'Bound : (e.world k').time ≤ time := by omega
  have reachedV := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k' v
    honest
  have reachedW := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
    receiver
  -- The signer's head descends from the root, and reads the checkpoint as its target.
  obtain ⟨head, supports, targetRead⟩ := signerHead_of_duty anchored start anchorSlot
    anchorBoundary roots covers honest receiver duty low lt k'Bound checkpointKnown
  exact comparable_of_target_read anchorSlot reachedV reachedW
    (agree v honest w receiver k' k k'Bound kBound) known checkpointKnown supports targetRead

/-- An honest duty for a checkpoint places its held block at or before the epoch's boundary. -/
private theorem checkpoint_slot_le_of_duty {anchor : Store preset fork}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from that store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Take a time bound `time`.
    {time : ℕ}
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- The signer `v` is honest.
    {v w : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `w` is honest, and the two are read at events `k'` and `k`.
    (receiver : w ∈ J) {k k' : ℕ}
    {data : AttestationData}
    -- At event `k'`, the signer may sign the vote `data` with its view and its store.
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world k').time ((e.world k').view v) ((e.world k').state v) data)
    -- The signer's event is by `time`.
    (k'Bound : (e.world k').time ≤ time)
    -- The receiver's event is by `time`.
    (kBound : (e.world k).time ≤ time)
    -- Take the block of the vote's target.
    {checkpointBlock : BeaconBlock preset fork}
    -- The receiver's store holds the block of the vote's target.
    (checkpointKnown : ((e.world k).state w).blocks[data.target.root]? = some checkpointBlock) :
    -- The epoch of the target has a first slot `boundary`.
    ∃ boundary, computeStartSlotAtEpoch preset data.target.epoch = .ok boundary ∧
      -- The target's block is at or before that slot.
      checkpointBlock.slot ≤ boundary := by
  obtain ⟨_, -, -, -, -, honestData, -⟩ := duty
  have reachedV := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k' v
    honest
  have reachedW := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
    receiver
  -- The duty's target read walks to the boundary.
  obtain ⟨_, -, targetRead⟩ := honestData.target_read reachedV anchorSlot
    anchorBoundary (roots v honest k' k'Bound) reachedW checkpointKnown
  obtain ⟨boundary, block, boundaryOk, held, le, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have same := agree v honest w receiver k' k k'Bound kBound _ _ _ held checkpointKnown
  subst same
  exact ⟨boundary, boundaryOk, le⟩

/-- A pinned quorum at the call's count gives its target, or an honest duty from its slot. -/
private theorem eq_target_or_later_duty_of_pin
    -- The caller `u` at event `n`, the receiver `w` at event `k`, and the count's slots and sets.
    {n k time margin M : ℕ} {anchor : Store preset fork} {u w : ValidatorIndex}
    {head : ForkChoiceNode} {slot first last current : Slot} {target : Checkpoint}
    {participants : Std.TreeSet ValidatorIndex} {voters : Finset ValidatorIndex}
    {state : BeaconState preset fork} {total : Gwei}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from that store.
    (start : ∀ a ∈ J, e.start a = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- Every block of the caller's store has a nonzero state root.
    (nonzero : HeldStateRootsNonzero ((e.world n).state u))
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The caller is honest.
    (caller : u ∈ J)
    -- Its event is by `time`.
    (callBound : (e.world n).time ≤ time)
    -- The caller reads the head `head`.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller reads the current slot `slot`.
    (callOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The slot `first` is the first slot of the epoch of `slot`.
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    -- The slot `last` is the slot before `slot`.
    (lastOk : subChecked slot 1 = .ok last)
    -- From the head, the caller reads the committees from `first` to `last` as `participants`.
    (participantsOk : ((e.world n).state u).getCommitteesBetweenSlots head.root first last =
      .ok participants)
    -- The receiver's justified checkpoint is of the epoch of `slot`.
    (epoch : ((e.world k).state w).justifiedCheckpoint.epoch = computeEpochAtSlot preset slot)
    -- The caller reads its current target.
    (targetOk : ((e.world n).state u).getCurrentTarget config head.root = .ok target)
    -- Every voter is honest.
    (honest : ∀ v ∈ voters, v ∈ J)
    -- The total plus `M` is below three times the stake of the voters in `state`.
    (quorum : total.toNat + M < 3 * stake (fun v => balanceAt state v.toNat) voters)
    -- Take any states `anc` and `fin` with the reads below.
    (countMargin : ∀ anc fin : BeaconState preset fork,
      -- The caller's store holds `anc` as the state of the target's block.
      ((e.world n).state u).blockStates[target.root]? = some anc →
      -- If the finalized checkpoint of `anc` is after the anchor's epoch, `fin` is its state.
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      -- Otherwise `fin` is the anchor state.
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      -- Then `M` is the margin plus the pin reserve of `state`, `anc` and `fin`.
      M = margin + pinReserve config state anc fin)
    -- Take any states `anc` and `fin` with the reads below.
    (pin : ∀ anc fin : BeaconState preset fork,
      -- The caller's store holds `anc` as the state of the target's block.
      ((e.world n).state u).blockStates[target.root]? = some anc →
      -- If the finalized checkpoint of `anc` is after the anchor's epoch, `fin` is its state.
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      -- Otherwise `fin` is the anchor state.
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      -- Assume three times the voters' stake exceeds the total plus the margin and the pin reserve.
      total.toNat + (margin + pinReserve config state anc fin) <
        3 * stake (fun v => balanceAt state v.toNat) voters →
      -- Then the receiver's checkpoint is the target, or a voter outside `participants` signed it.
      ((e.world k).state w).justifiedCheckpoint = target ∨ ∃ v ∈ voters, v ∉ participants ∧
        -- That voter signed it in a sent message, in a vote of a slot before `current`.
        ∃ i, ∃ m ∈ (e.world i).sent, ∃ data,
          (v, data) ∈ statements config checks anchorState anchorBlock m ∧
          data.target = ((e.world k).state w).justifiedCheckpoint ∧ data.slot < current) :
    -- The receiver's justified checkpoint is the target, or an honest `v` has a duty at event `j`.
    ((e.world k).state w).justifiedCheckpoint = target ∨ ∃ v ∈ J, ∃ j data,
      -- At that event, `v` may sign a vote `data` with its view and its store.
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        (e.world j).time ((e.world j).view v) ((e.world j).state v) data ∧
      -- The target of `data` is the receiver's justified checkpoint.
      data.target = ((e.world k).state w).justifiedCheckpoint ∧
      -- The slot of `data` is at or after `slot` and before `current`.
      slot ≤ data.slot ∧ data.slot < current := by
  have reached := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) n u
    caller
  -- The count's reserve reads the target block's state and that state's finalized state.
  obtain ⟨anc, ancOk⟩ := exists_blockState_of_currentTarget reached targetOk
  obtain ⟨fin, finRead, finAnchor, -⟩ :=
    Store.Reachable.finalizedState_of_blockState reached sound anchorSlot params nonzero ancOk
  rw [countMargin anc fin ancOk finRead finAnchor] at quorum
  rcases pin anc fin ancOk finRead finAnchor quorum with
    eq | ⟨v, voter, unseen, i, m, sent, data, member, dataTarget, dataBefore⟩
  · exact .inl eq
  -- A voter outside the committees seen so far has its duty at or after the call's slot.
  have honestV := honest v voter
  obtain ⟨j, -, duty⟩ := e.exists_maySign_of_signed sent member honestV
  have dutyCopy := duty
  obtain ⟨index, assigned, -⟩ := dutyCopy
  have epochSlot : data.target.epoch = computeEpochAtSlot preset slot := by
    rw [dataTarget, epoch]
  have low := boundary_le_of_duty duty (by rw [epochSlot]; exact firstOk)
  have after := duty_after_call anchored start params.slots params.lookahead windows caller
    callBound headOk callOk firstOk lastOk participantsOk honestV unseen low assigned
  exact .inr ⟨v, honestV, j, data, duty, dataTarget, after, dataBefore⟩

/-- The receiver's justified checkpoint is comparable with the root, given the count's pin. -/
private theorem justified_comparable_of_pin {anchor : Store preset fork} {Δ time T : ℕ}
    -- The anchor's justified epoch, a horizon of epochs, and the margin of the count.
    {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each honest store starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- The increment of effective balances is positive.
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The justified checkpoint of the anchor store is of epoch `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time`, honest justified and unrealized justified checkpoints agree by `horizon`.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an up-to-date honest store justified after `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- The caller `u` is honest, at event `n`.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The caller's store is up to date with its view.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    -- The tracked variables, the caller's head, the start `base`, the confirmed root, and an epoch.
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {base root : Root}
    {callerEpoch : Epoch}
    -- The caller reads the head `head`.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller reads the current epoch `callerEpoch`.
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    -- The call confirmed `root` from `base`, with its checkpoint inputs.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      base root)
    -- The call is at or before `T`.
    (callLe : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from `base`, from the call through `time`.
    (baseCovers : HonestHeadsCover (e := e) base (e.world n).time (time + 1))
    -- Every up-to-date honest head descends from the root, from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T)
    -- Every up-to-date honest store holds the root, from the call through `time`.
    (holds : HonestHoldsFrom (e := e) root (e.world n).time time)
    -- The receiver `w` is honest, at event `k`, with a head `hd`.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} {hd : ForkChoiceNode}
    -- The receiver's event is at time `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date with its view.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver reads the head `hd`.
    (hdOk : ((e.world k).state w).getHead config = .ok hd)
    -- The receiver's justified checkpoint is of the caller's epoch or earlier.
    (early : ((e.world k).state w).justifiedCheckpoint.epoch ≤ callerEpoch)
    -- The target or unseen signer step holds at the caller's count, for the reads below.
    (pin : ∀ {state anc fin : BeaconState preset fork} {total : Gwei} {target : Checkpoint}
      {voters : Finset ValidatorIndex} {participants : Std.TreeSet ValidatorIndex} {slot : Slot},
      -- The caller reads its pulled-up head state `state`.
      ((e.world n).state u).getPulledUpHeadState config head.root = .ok state →
      -- The total active balance of that state is `total`.
      getTotalActiveBalance state = .ok total →
      -- The caller reads its current target.
      ((e.world n).state u).getCurrentTarget config head.root = .ok target →
      -- The caller's store holds `anc` as the state of the target's block.
      ((e.world n).state u).blockStates[target.root]? = some anc →
      -- If the finalized checkpoint of `anc` is after the anchor's epoch, `fin` is its state.
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      -- Otherwise `fin` is the anchor state.
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      -- The caller's epoch is after the anchor's, and it is the epoch of the target.
      anchorEpoch < callerEpoch → target.epoch = callerEpoch →
      -- Each voter is honest, active, and signs the target or lies outside `participants`.
      (∀ v ∈ voters, v ∈ J ∧ v ∈ activeVoters state ∧
        (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) →
      -- Three times the voters' stake exceeds the total plus the margin and the pin reserve.
      total.toNat + (margin + pinReserve config state anc fin) <
        3 * stake (fun v => balanceAt state v.toNat) voters →
      -- The receiver reads the current slot `slot`.
      ((e.world k).state w).getCurrentSlot config = .ok slot →
      -- The receiver's justified checkpoint is of the caller's epoch.
      ((e.world k).state w).justifiedCheckpoint.epoch = callerEpoch →
      -- Then that checkpoint is the target.
      ((e.world k).state w).justifiedCheckpoint = target ∨
        -- Or a voter outside `participants` signed a vote for it, at a slot before `slot`.
        ∃ v ∈ voters, v ∉ participants ∧ ∃ i, ∃ m ∈ (e.world i).sent, ∃ data,
          (v, data) ∈ statements config checks anchorState anchorBlock m ∧
          data.target = ((e.world k).state w).justifiedCheckpoint ∧ data.slot < slot) :
    -- Either, in the receiver's store, its justified checkpoint's block descends from the root.
    ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or the root descends from that block.
      ((e.world k).state w).isAncestor { root }
        { root := ((e.world k).state w).justifiedCheckpoint.root } = .ok true := by
  have nBound : (e.world n).time ≤ time := callLe.trans high
  have kBound : (e.world k).time ≤ time := atTime ▸ high
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := params.slots
  have forward := e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored)
  have sr := (forward n u caller).reachable
  have rr := (forward k w receiver).reachable
  have common := agree u caller w receiver n k nBound kBound
  obtain ⟨checked, onChain, targetVotes, -, -, -⟩ := inputs
  have rootAbove : ((e.world n).state u).isAncestor head ⟨root, .pending⟩ = .ok true := by
    rw [Store.isAncestor_getHead_root headOk]
    exact onChain
  have callerBase := baseCovers _ le_rfl (by omega) u caller n head rfl upToDate headOk
  have receiverBase := baseCovers (e.world k).time (by omega) (by omega) w receiver k hd rfl ready
    hdOk
  have receiverJ := Store.isAncestor_getHead hdOk
  obtain ⟨sb, sk⟩ := Store.held_of_isAncestor callerBase
  obtain ⟨rb, rk⟩ := Store.held_of_isAncestor rootAbove
  obtain ⟨rsb, rsk⟩ := Store.held_of_isAncestor receiverBase
  have seq := common _ _ _ sk rsk
  subst rsb
  obtain ⟨jb, jk⟩ := Store.held_of_isAncestor receiverJ
  obtain ⟨rootBlock, known⟩ := holds w receiver k (by omega) kBound ready
  -- Compare the base with the root before comparing the receiver's justification with the base.
  rcases Store.comparable_of_ancestors sk rk callerBase rootAbove with below | above
  · have copied := copy_ancestor anchorSlot sr rr common rsk below
    have supported := Store.isAncestor_trans rsk known receiverBase copied
    exact Store.comparable_of_ancestors jk known receiverJ supported
  have baseBelow := copy_ancestor anchorSlot sr rr common known above
  rcases Store.comparable_of_ancestors jk rsk receiverJ receiverBase with aboveJ | belowJ
  swap
  · exact .inr (Store.isAncestor_trans rsk jk baseBelow belowJ)
  by_cases reverse : ((e.world k).state w).isAncestor ⟨base, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true
  · exact .inr (Store.isAncestor_trans rsk jk baseBelow reverse)
  -- The justified block strictly descends from the base.
  have baseStrict : sb.slot < jb.slot := by
    by_contra notLt
    obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor rsk aboveJ
    rw [Store.getAncestor_of_le jk (UInt64.not_lt.mp notLt), Except.ok.injEq] at walk
    rw [← walk] at rooted
    apply reverse
    rw [← show ((e.world k).state w).justifiedCheckpoint.root = base from rooted]
    exact Store.isAncestor_self jk
  obtain ⟨epoch, slot, rootEpoch, baseEpoch, epochOk, slotOk, rootEpochOk, baseEpochOk,
    age, tests⟩ := checked
  have callerEq := Except.ok.inj (callerEpochOk.symm.trans epochOk)
  subst callerEpoch
  obtain ⟨current, currentOk, -, -⟩ :=
    (forward k w receiver).slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have currentEpochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have cpHorizon : ((e.world k).state w).justifiedCheckpoint.epoch ≤ horizon := UInt64.le_trans
    ((forward k w receiver).justified_epoch_le_current sound slots
      (UInt64.le_of_eq anchorSlot) currentEpochOk).1
    (bounded w receiver k _ kBound currentEpochOk)
  -- The receiver's justification is after the anchor: the anchor's block is below every block.
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
  have anchorEq : anchorEpoch = getCurrentEpoch anchorState := by
    rw [← anchorOk, anchorRun.justifiedCheckpointOk]
  have afterAnchor : anchorEpoch < ((e.world k).state w).justifiedCheckpoint.epoch := by
    have finalLower : getCurrentEpoch anchorState ≤
        ((e.world k).state w).finalizedCheckpoint.epoch := by
      rcases UInt64.le_total ((e.world k).state w).finalizedCheckpoint.epoch
          (getCurrentEpoch anchorState) with le | le
      · exact UInt64.le_of_eq (rr.finalized_eq_anchor_of_epoch_le le).1.symm
      · exact le
    have lower := UInt64.le_trans finalLower (rr.finalized_le_justified sound)
    rw [← anchorEq] at lower
    by_contra old
    have eq := UInt64.le_antisymm (UInt64.not_lt.mp old) lower
    have zeroBound : (e.world 0).time ≤ time := (e.monotone_time (Nat.zero_le k)).trans kBound
    have zeroJ : ((e.world 0).state w).justifiedCheckpoint = anchor.justifiedCheckpoint := by
      change (e.start w).justifiedCheckpoint = _
      rw [start w receiver]
    have same := selected w receiver w receiver k 0 kBound zeroBound _ _ (.inl rfl) (.inl rfl)
      (by rw [zeroJ, eq, anchorOk]) cpHorizon
    rw [same, zeroJ, anchorRun.justifiedCheckpointOk] at jk
    obtain ⟨r, hr, held⟩ := rr.anchor_known
    cases anchorRun.anchorRoot_eq hr
    rw [held, Option.some.injEq] at jk
    subst jb
    exact UInt64.not_le.mpr baseStrict (sr.anchorSlot_le (UInt64.le_of_eq anchorSlot) sk)
  -- An honest signer of the justified checkpoint places its block at its epoch boundary.
  obtain ⟨v, honest, i, iLe, m, sent, data, member, target, dataBefore⟩ :=
    signed w receiver k current (Nat.zero_le _) kBound ready currentOk afterAnchor
  obtain ⟨k', k'Lt, duty⟩ := e.exists_maySign_of_signed sent member honest
  have k'Le : (e.world k').time ≤ (e.world k).time :=
    (e.monotone_time k'Lt.le).trans iLe
  have jkData : ((e.world k).state w).blocks[data.target.root]? = some jb := by
    rw [target]
    exact jk
  obtain ⟨boundary, boundaryOk, cpBefore⟩ := checkpoint_slot_le_of_duty anchored start anchorSlot
    anchorBoundary roots agree honest receiver duty (by omega) kBound jkData
  have baseEpochEq : computeEpochAtSlot preset sb.slot = baseEpoch := by
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr sk, bind, Except.bind, pure,
      Except.pure] using baseEpochOk
  have epochStrict : baseEpoch < data.target.epoch := by
    have lt := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_lt_of_le baseStrict cpBefore)
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    rw [← baseEpochEq, UInt64.lt_iff_toNat_lt, computeEpochAtSlot, UInt64.toNat_div]
    exact (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have epochEq : data.target.epoch = epoch := by
    have lt := UInt64.lt_iff_toNat_lt.mp epochStrict
    have le := UInt64.le_iff_toNat_le.mp early
    rw [← target] at le
    exact UInt64.toNat_inj.mp (by omega)
  have cpEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = epoch := target ▸ epochEq
  have boundaryEpochOk : computeStartSlotAtEpoch preset epoch = .ok boundary := epochEq ▸ boundaryOk
  obtain ⟨callSlot, callBegin, callSlotOk, callBeginOk, atCall⟩ := atSlot
  have callEq := Except.ok.inj (callSlotOk.symm.trans slotOk)
  subst callSlot
  have slotEpoch : computeEpochAtSlot preset slot = epoch := by
    simpa [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure] using epochOk
  -- An honest duty for the receiver's checkpoint from the call's slot on settles it.
  have viaDuty {v : ValidatorIndex} (honest : v ∈ J) {k' : ℕ} {data : AttestationData}
      (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        (e.world k').time ((e.world k').view v) ((e.world k').state v) data)
      (dataTarget : data.target = ((e.world k).state w).justifiedCheckpoint)
      (after : slot ≤ data.slot) (before : data.slot < current) :
      ((e.world k).state w).isAncestor
          ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
        ((e.world k).state w).isAncestor ⟨root, .pending⟩
          ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true := by
    obtain ⟨low, lt⟩ := duty_window_of_slot_le start fits callBeginOk receiver ready currentOk
      honest duty after before
    have jk' : ((e.world k).state w).blocks[data.target.root]? = some jb := by
      rw [dataTarget]
      exact jk
    have low' : (e.world n).time ≤ (e.world k').time := by omega
    have lt' : (e.world k').time < T := by omega
    have result := comparable_of_duty anchored start anchorSlot anchorBoundary roots agree
      covers high honest receiver duty low' lt' kBound known jk'
    rwa [dataTarget] at result
  -- At the epoch's first slot, the justification's own signer votes from the call on.
  by_cases callBefore : slot ≤ boundary
  · exact viaDuty honest duty target
      (UInt64.le_trans callBefore (boundary_le_of_duty duty boundaryOk)) dataBefore
  have offStart : isStartSlotAtEpoch preset slot = .ok false := by
    unfold isStartSlotAtEpoch computeSlotsSinceEpochStart
    rw [slotEpoch, boundaryEpochOk]
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    apply decide_eq_false
    intro zero
    have below := UInt64.le_of_lt (UInt64.not_le.mp callBefore)
    have eqNat := congrArg UInt64.toNat zero
    rw [UInt64.toNat_sub_of_le _ _ below] at eqNat
    exact callBefore (UInt64.le_iff_toNat_le.mpr (by simpa using Nat.le_of_sub_eq_zero eqNat))
  -- The count carries the pin reserve of the call's pulled-up, target and finalized states.
  have nonzero := roots u caller n nBound
  obtain ⟨M, count, countMargin⟩ := pinned_count sr sound anchorSlot params nonzero
    (targetVotes slot slotOk offStart)
  -- Off the first slot, a counted quorum pins the justification to the target, or an unseen voter.
  have numeric {state : BeaconState preset fork} {total : Gwei} {target' : Checkpoint}
      {first last : Slot} {participants : Std.TreeSet ValidatorIndex}
      {voters : Finset ValidatorIndex}
      (stateOk : ((e.world n).state u).getPulledUpHeadState config head.root = .ok state)
      (totalOk : getTotalActiveBalance state = .ok total)
      (targetOk : ((e.world n).state u).getCurrentTarget config head.root = .ok target')
      (targetEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok target'.epoch)
      (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
      (lastOk : subChecked slot 1 = .ok last)
      (participantsOk : ((e.world n).state u).getCommitteesBetweenSlots head.root first last =
        .ok participants)
      (read : ((e.world n).state u).getCheckpointBlock head.root target'.epoch = .ok target'.root)
      (members : ∀ v ∈ voters, v ∈ J ∧
        v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget e v target' (e.world n).time ∨ v ∉ participants))
      {support : Gwei} (check : total.toNat < 3 * support.toNat)
      (bound : 3 * support.toNat + M ≤ 3 * stake (fun v => balanceAt state v.toNat) voters) :
      ((e.world k).state w).isAncestor
          ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
        ((e.world k).state w).isAncestor ⟨root, .pending⟩
          ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true := by
    have targetEpoch : target'.epoch = epoch := Except.ok.inj (targetEpochOk.symm.trans epochOk)
    rcases eq_target_or_later_duty_of_pin anchored start anchorSlot sound params nonzero windows
        caller nBound headOk slotOk firstOk lastOk participantsOk (cpEpoch.trans slotEpoch.symm)
        targetOk (fun v hv => (members v hv).1) (by omega)
        (fun _ _ ancOk finRead finAnchor => countMargin stateOk targetOk ancOk finRead finAnchor)
        (fun _ _ ancOk finRead finAnchor quorum => pin stateOk totalOk targetOk ancOk finRead
          finAnchor (cpEpoch ▸ afterAnchor) targetEpoch members quorum currentOk cpEpoch) with
      eq | ⟨v, honest, k', data, duty, dataTarget, after, dataBefore⟩
    · rw [← eq] at read
      exact comparable_of_target_read anchorSlot sr rr common known jk onChain read
    · exact viaDuty honest duty dataTarget after dataBefore
  have baseNe : baseEpoch ≠ epoch := by
    rw [← epochEq]
    exact UInt64.ne_of_lt epochStrict
  by_cases rootCurrent : rootEpoch = epoch
  · have check : ((e.world n).state u).willCurrentTargetBeJustified config head.root =
        .ok true := by
      rcases tests with old | current
      · exact (old.2.1 rootCurrent).elim
      · exact current.2.1 rootCurrent baseNe
    obtain ⟨state, total, support, -, -, stateOk, totalOk, supportOk, -, -, -⟩ :=
      Store.willCurrentTargetBeJustified_eq_ok_true_iff.mp check
    have twoThirds := Store.two_mul_le_three_mul_of_willCurrentTargetBeJustified stateOk totalOk
      supportOk check
    obtain ⟨target', slot', first, last, participants, voters, targetOk, slotOk', targetEpochOk,
      firstOk, lastOk, participantsOk, read, members, bound⟩ :=
      quorum_of_count count stateOk supportOk
    cases Except.ok.inj (slotOk'.symm.trans slotOk)
    have floor := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok totalOk))
    exact numeric stateOk totalOk targetOk targetEpochOk firstOk lastOk participantsOk read members
      (by omega) bound
  · have check : ((e.world n).state u).willNoConflictingCheckpointBeJustified config head.root =
        .ok true := by
      rcases tests with old | current
      · exact (old.2.2.2 offStart).1
      · exact (current.2.2 rootCurrent).2 offStart
    obtain ⟨target0, target0Ok, _⟩ := bind_ok_iff.mp check
    rcases (Store.willNoConflictingCheckpointBeJustified_eq_ok_true_iff target0Ok).mp check with
      unrealized | ⟨state, total, support, thrice, stateOk, totalOk, supportOk, productOk, lt⟩
    · have targetOk := unrealized ▸ target0Ok
      obtain ⟨epoch', block, epochOk', read, eq⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
      cases Except.ok.inj (epochOk'.symm.trans epochOk)
      have same := selected w receiver u caller k n kBound nBound _ _ (.inl rfl) (.inr rfl)
        (by rw [eq, cpEpoch]) cpHorizon
      rw [same, eq] at jk ⊢
      exact comparable_of_target_read anchorSlot sr rr common known jk onChain read
    · obtain ⟨target', slot', first, last, participants, voters, targetOk, slotOk', targetEpochOk,
        firstOk, lastOk, participantsOk, read, members, bound⟩ :=
        quorum_of_count count stateOk supportOk
      cases Except.ok.inj (slotOk'.symm.trans slotOk)
      have productNat := (mulChecked_ok_iff.mp productOk).2
      have less := UInt64.lt_iff_toNat_lt.mp lt
      simp only [UInt64.toNat_ofNat] at productNat
      exact numeric stateOk totalOk targetOk targetEpochOk firstOk lastOk participantsOk read
        members (by omega) bound

/-- At time `T`, an honest store's justified checkpoint is comparable with the confirmed root. -/
theorem Execution.justified_comparable_of_checked {anchor : Store preset fork} {Δ time T : ℕ}
    -- The anchor's justified epoch, a horizon of epochs, the margin, and a genesis state `g`.
    {anchorEpoch horizon : Epoch} {margin : ℕ} {g : ForkedBeaconState preset}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each honest store starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- The increment of effective balances is positive.
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The justified checkpoint of the anchor store is of epoch `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent (e := e) time)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Up to `time`, every held honest state is before the next configured fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    -- Up to `time`, every run to a held state meets the stake floor of direct safety at `horizon`.
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    -- Up to `time`, eligible held terminal states have stake above three halves of an increment.
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    -- Up to `time`, an honest set of a call's voters pins the justified checkpoints of its epoch.
    (pins : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified after `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- The caller `u` is honest, at event `n`.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The caller's store is up to date with its view.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    -- The tracked variables, the caller's head, the start `base`, the confirmed root, and an epoch.
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {base root : Root}
    {callerEpoch : Epoch}
    -- The caller reads the head `head`.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller reads the current epoch `callerEpoch`.
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    -- The call confirmed `root` from `base`, with its checkpoint inputs.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      base root)
    -- The call is at or before `T`.
    (callLe : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from `base`, from the call through `time`.
    (baseCovers : HonestHeadsCover (e := e) base (e.world n).time (time + 1))
    -- Every up-to-date honest head descends from the root, from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T)
    -- Every up-to-date honest store holds the root, from the call through `time`.
    (holds : HonestHoldsFrom (e := e) root (e.world n).time time)
    -- The receiver `w` is honest, at event `k`, with a head `hd`.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} {hd : ForkChoiceNode}
    -- The receiver's event is at time `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date with its view.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver reads the head `hd`.
    (hdOk : ((e.world k).state w).getHead config = .ok hd)
    -- The receiver's justified checkpoint is of the caller's epoch or earlier.
    (early : ((e.world k).state w).justifiedCheckpoint.epoch ≤ callerEpoch) :
    -- Either, in the receiver's store, its justified checkpoint's block descends from the root.
    (((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or the root descends from that block.
      ((e.world k).state w).isAncestor { root }
        { root := ((e.world k).state w).justifiedCheckpoint.root } = .ok true) ∨
      -- Or two honest stores collide on a block by `time`.
      HonestCollision (e := e) time ∨
      -- Or two honest stores hold different justified checkpoints of one epoch, with evidence.
      CrossStoreJustifiedEvidence (e := e) pre time := by
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases e.selectedCheckpointsAgree_or_evidence anchored start anchorSlot roots absent params
      genesis pre heldEarly enough terminal with selected | evidence
  swap
  · exact .inr (.inr evidence)
  exact .inl (justified_comparable_of_pin anchored sound anchorSlot anchorBoundary start
    slots fits windows params incrementPositive anchorOk bounded roots agree selected signed caller
    upToDate atSlot headOk callerEpochOk inputs callLe high baseCovers covers holds receiver atTime
    ready hdOk early
    (fun stateOk totalOk targetOk ancOk finRead finAnchor after targetEpoch members quorum
        currentOk cpEpoch =>
      (Execution.target_eq_or_unseen_signer slots pins caller (callLe.trans high)
        ⟨head, headOk, rfl⟩ stateOk totalOk callerEpochOk targetOk ancOk finRead finAnchor after
        targetEpoch members quorum receiver (Nat.zero_le _) (atTime ▸ high) ready currentOk
        cpEpoch).resolve_right (e.not_honestCollision_of_agree agree)))

/-- After the no-conflict test, a checkpoint of the target's epoch is the target or voted later.

The checkpoint is an up-to-date honest receiver's justified checkpoint.

A later vote is an honest duty at or after the call and before the receiver's event. -/
theorem Execution.target_or_later_duty_of_noConflictingCheckpoint
    {Δ time : ℕ} {anchor : Store preset fork} {horizon : Epoch} {margin : ℕ}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from that store.
    (start : ∀ a ∈ J, e.start a = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores read current epochs at most `horizon`.
    (storeBound : HonestStoreEpochsBounded (e := e) horizon time)
    -- Up to `time`, honest stores agree on the block at each common root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time`, honest justified and unrealized justified checkpoints agree by `horizon`.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest set of a call's voters pins the justified checkpoints of its epoch.
    (pins : JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch margin 0 time)
    {u w : ValidatorIndex}
    -- The caller `u`, at event `n`, is honest.
    (caller : u ∈ J)
    -- The receiver `w`, at event `k`, is honest.
    (receiver : w ∈ J) {n k : ℕ}
    {head : ForkChoiceNode} {target : Checkpoint}
    -- The caller reads the head `head`.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- That head passes the no-conflict test.
    (check : ((e.world n).state u).willNoConflictingCheckpointBeJustified config head.root =
      .ok true)
    -- The caller reads its current target.
    (targetOk : ((e.world n).state u).getCurrentTarget config head.root = .ok target)
    -- The call's count holds with its pin reserve.
    (reserved : ReservedTargetVotes (e := e) margin u n head.root)
    -- The target is after the anchor's justified epoch.
    (afterAnchor : anchor.justifiedCheckpoint.epoch < target.epoch)
    {callSlot : Slot} {callBegin : UInt64}
    -- The caller's current slot is `callSlot`.
    (callOk : ((e.world n).state u).getCurrentSlot config = .ok callSlot)
    -- That slot starts at `callBegin`.
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callBegin)
    -- The call is at that time.
    (atCall : (e.world n).time = callBegin.toNat)
    -- The caller's event is by the limit.
    (callBound : (e.world n).time ≤ time)
    -- The receiver's event is by the limit too, before or after the caller's.
    (byTime : (e.world k).time ≤ time)
    -- The receiver is up to date.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- Its justified checkpoint is of the target epoch.
    (sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = target.epoch) :
    -- The receiver's justified checkpoint is the target.
    ((e.world k).state w).justifiedCheckpoint = target ∨
      -- Or an honest `v` has a duty at event `j` whose vote has that checkpoint as its target.
      ∃ v ∈ J, ∃ j data,
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
          (e.world j).time ((e.world j).view v) ((e.world j).state v) data ∧
        data.target = ((e.world k).state w).justifiedCheckpoint ∧
        -- The duty is at or after the call and before the receiver's event.
        (e.world n).time ≤ (e.world j).time ∧ (e.world j).time < (e.world k).time := by
  -- The call reads a slot, so the slot duration is positive.
  have slots := Store.slotDuration_pos callOk
  have forward := e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored)
  have sr := (forward n u caller).reachable
  have nonzero := roots u caller n callBound
  -- The target carries the caller's store epoch, which is within the horizon.
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch := by
    obtain ⟨epoch, root, epochOk, -, eq⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
    rw [eq]
    exact epochOk
  have inHorizon := storeBound u caller n target.epoch callBound epochOk
  obtain ⟨M, count, countMargin⟩ := pinned_count sr sound anchorSlot params nonzero reserved
  rcases quorum_of_no_conflicting_checkpoint count check with unrealized |
    ⟨state, total, target', slot, epochStart, last, participants, voters, stateOk, totalOk,
      targetOk', slotOk, -, epochStartOk, lastOk, participantsOk, -, members, quorum⟩
  -- The target is the caller's unrealized justified checkpoint, of the receiver's epoch.
  · have same := Except.ok.inj (targetOk.symm.trans unrealized)
    have agreed := selected w receiver u caller k n byTime callBound _ _ (.inl rfl) (.inr rfl)
      (by rw [← same, sameEpoch]) (sameEpoch ▸ inHorizon)
    exact .inl (agreed.trans same.symm)
  have targetEq := Except.ok.inj (targetOk'.symm.trans targetOk)
  subst target'
  have slotEq := Except.ok.inj (slotOk.symm.trans callOk)
  subst slot
  have slotEpoch : target.epoch = computeEpochAtSlot preset callSlot := by
    have callEpochOk : ((e.world n).state u).getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset callSlot) := by
      simp [Store.getCurrentStoreEpoch, callOk, bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (epochOk.symm.trans callEpochOk)
  obtain ⟨current, currentOk, -, -⟩ :=
    (forward k w receiver).slots_le_current slots (UInt64.le_of_eq anchorSlot)
  -- The pin at the caller's count gives the target, or an honest duty after the call.
  rcases eq_target_or_later_duty_of_pin anchored start anchorSlot sound params nonzero windows
      caller callBound headOk callOk epochStartOk lastOk participantsOk (sameEpoch.trans slotEpoch)
      targetOk (fun v hv => (members v hv).1) quorum
      (fun _ _ ancOk finRead finAnchor => countMargin stateOk targetOk ancOk finRead finAnchor)
      (fun _ _ ancOk finRead finAnchor quorum =>
        (Execution.target_eq_or_unseen_signer slots pins caller callBound ⟨head, headOk, rfl⟩
          stateOk totalOk epochOk targetOk ancOk finRead finAnchor afterAnchor rfl members quorum
          receiver (Nat.zero_le _) byTime ready currentOk sameEpoch).resolve_right
          (e.not_honestCollision_of_agree agree)) with
    eq | ⟨v, honest, j, data, duty, dataTarget, after, before⟩
  · exact .inl eq
  -- The duty falls between the call and the receiver's event.
  obtain ⟨low, high⟩ := duty_window_of_slot_le start fits callBeginOk receiver ready currentOk
    honest duty after before
  exact .inr ⟨v, honest, j, data, duty, dataTarget, atCall.le.trans low, high⟩

/-- A justified checkpoint of the target epoch descends from a covered root up to its first slot.

The honest call is at a slot start and passes the no-conflict test for that target.

The receiver is honest and up to date, and both events are by the limit, in either order.

Otherwise two honest stores collide on a block, or give cross-store justified evidence. -/
theorem Execution.justified_descends_of_noConflictingCheckpoint
    {Δ time : ℕ} {anchor : Store preset fork} {horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset}
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from that store.
    (start : ∀ a ∈ J, e.start a = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Through the limit, honest duties agree with the committee windows read from eligible heads.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- Through the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Through the limit, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent (e := e) time)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from it to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Through the limit, honest stores read current epochs at most `horizon`.
    (storeBound : HonestStoreEpochsBounded (e := e) horizon time)
    -- Every run to a held state meets the stake floor of direct safety at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    -- Eligible held terminal states have stake above three halves of an increment.
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    -- Through the limit, held block states are before the next scheduled fork.
    (early : HeldStatesBeforeUpgrade (e := e) time)
    -- Through the limit, honest voters of a call pin the justified checkpoints of its epoch.
    (pins : JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch margin 0 time)
    {u w : ValidatorIndex}
    -- The caller `u`, at event `n`, is honest.
    (caller : u ∈ J)
    -- The receiver `w`, at event `k`, is honest.
    (receiver : w ∈ J) {n k : ℕ}
    {head : ForkChoiceNode} {target : Checkpoint}
    -- The caller reads the head `head`.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- That head passes the no-conflict test.
    (check : ((e.world n).state u).willNoConflictingCheckpointBeJustified config head.root =
      .ok true)
    -- The caller reads its current target.
    (targetOk : ((e.world n).state u).getCurrentTarget config head.root = .ok target)
    -- The call's count holds with its pin reserve.
    (reserved : ReservedTargetVotes (e := e) margin u n head.root)
    -- The target is after the anchor's justified epoch.
    (afterAnchor : anchor.justifiedCheckpoint.epoch < target.epoch)
    {callSlot : Slot} {callBegin : UInt64}
    -- The caller's current slot is `callSlot`.
    (callOk : ((e.world n).state u).getCurrentSlot config = .ok callSlot)
    -- That slot starts at `callBegin`.
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callBegin)
    -- The call is at that time.
    (atCall : (e.world n).time = callBegin.toNat)
    {root : Root} {rootBlock : BeaconBlock preset fork}
    -- The caller holds the root's block.
    (rootHeld : ((e.world n).state u).blocks[root]? = some rootBlock)
    -- The caller's head descends from the root.
    (descends : ((e.world n).state u).isAncestor { root := head.root } { root } = .ok true)
    -- The root's block is at or before the first slot of the target epoch.
    (rootLe : rootBlock.slot.toNat ≤ target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Up-to-date honest heads descend from the root from the call until the receiver's event.
    (covers : HonestHeadsCover (e := e) root (e.world n).time (e.world k).time)
    -- The caller's event is by the limit.
    (callBound : (e.world n).time ≤ time)
    -- The receiver's event is by the limit too, before or after the caller's.
    (byTime : (e.world k).time ≤ time)
    -- The receiver is up to date.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- Its justified checkpoint is of the target epoch.
    (sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = target.epoch) :
    -- In the receiver's store, its justified block descends from the root.
    ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or two honest stores collide on one root by the limit.
      HonestCollision (e := e) time ∨
      -- Or two honest stores hold different (unrealized) justified checkpoints of one epoch.
      CrossStoreJustifiedEvidence (e := e) pre time := by
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases e.selectedCheckpointsAgree_or_evidence anchored start anchorSlot roots absent params
      genesis pre early enough terminal with selected | evidence
  swap
  · exact .inr (.inr evidence)
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated pre genesis
  have reached := fun i a (ha : a ∈ J) =>
    e.reachable (fun b hb => (start b hb) ▸ Store.Reachable.anchor anchored) i a ha
  -- The receiver holds its justified block.
  obtain ⟨justifiedBlock, justifiedKnown⟩ := (reached k w receiver).checkpoint_held sound
    (UInt64.le_of_eq anchorSlot) params.slots (by have := params.roots; omega)
    (Execution.anchor_stateRoot_nonzero anchored start roots receiver byTime)
    (checkpoint := ((e.world k).state w).justifiedCheckpoint) (by simp)
  rcases Execution.target_or_later_duty_of_noConflictingCheckpoint anchored start anchorSlot
      sound fits windows params roots storeBound agree selected pins caller receiver headOk check
      targetOk reserved afterAnchor callOk callBeginOk atCall callBound byTime ready sameEpoch with
    eq | ⟨v, honest, j, data, duty, dataTarget, low, high⟩
  · -- The target is the head's checkpoint block, at or above the root, and the receiver holds it.
    obtain ⟨epoch, targetRoot, -, read, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
    have above := Store.isAncestor_of_getCheckpointBlock_above rootHeld descends read rootLe
    rw [eq] at justifiedKnown ⊢
    exact .inl (copy_ancestor anchorSlot (reached n u caller) (reached k w receiver)
      (agree u caller w receiver n k callBound byTime) justifiedKnown above)
  · -- A later signer's head is above the root, so its target is too.
    rcases justified_descends_of_duty anchored start anchorSlot anchorBoundary roots caller rootHeld
        callBound covers byTime receiver rfl ⟨justifiedBlock, justifiedKnown⟩
        (by rw [sameEpoch]; exact rootLe) honest duty dataTarget low high with above | collision
    · exact .inl above
    · exact .inr (.inl collision)

section

variable {Δ time : ℕ} {anchor : Store preset fork} {horizon : Epoch} {margin : ℕ}
  {g : ForkedBeaconState preset}
  -- The anchor and its store: every honest store starts there, at an epoch boundary.
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  (start : ∀ a ∈ J, e.start a = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
  (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
  -- The slot duration is positive, the delay fits a slot, and honest stores agree on duty windows.
  (slots : 0 < config.SLOT_DURATION_MS) (fits : DelayFits fork config genesisTimeMs Δ)
  (windows : AssignmentWindowAgreement (e := e) time) (params : DirectSafety.Parameters preset)
  -- Through the limit, honest stores hold only blocks with nonzero state roots.
  (roots : HeldBlockStateRootsNonzero (e := e) time)
  -- Through the limit, no honest store holds the anchor's parent.
  (absent : AnchorParentAbsent (e := e) time)
  -- The anchor state comes from genesis by a run.
  (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
  -- Honest store epochs are within the horizon, with the run and terminal stake floors.
  (storeBound : HonestStoreEpochsBounded (e := e) horizon time)
  (enough : HeldRunStakeFloor (e := e) pre horizon time)
  (terminal : HeldTerminalStakeFloor (e := e) horizon time)
  {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
  {head : ForkChoiceNode} {origin : Root} {target : Checkpoint}
  -- The caller's head passes the no-conflict test for its current target.
  (headOk : ((e.world n).state u).getHead config = .ok head)
  (check : ((e.world n).state u).willNoConflictingCheckpointBeJustified config head.root =
    .ok true)
  (targetOk : ((e.world n).state u).getCurrentTarget config head.root = .ok target)
  -- The call's count is reserved, and the target is after the anchor's justified epoch.
  (reserved : ReservedTargetVotes (e := e) margin u n head.root)
  (afterAnchor : anchor.justifiedCheckpoint.epoch < target.epoch)
  -- The call is at the start of its slot.
  {callSlot : Slot} {callBegin : UInt64}
  (callOk : ((e.world n).state u).getCurrentSlot config = .ok callSlot)
  (callBeginOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callBegin)
  (atCall : (e.world n).time = callBegin.toNat)
  -- The origin is a block of the target epoch on the caller's head chain.
  (originEpochOk : ((e.world n).state u).getBlockEpoch origin = .ok target.epoch)
  (descends : ((e.world n).state u).isAncestor ⟨head.root, .pending⟩ ⟨origin, .pending⟩ =
    .ok true)
  -- Up-to-date honest heads descend from the origin from the call through the next epoch's start.
  {nextEpoch : Epoch} {first : Slot} {begin : UInt64}
  (nextOk : addChecked target.epoch 1 = .ok nextEpoch)
  (firstOk : computeStartSlotAtEpoch preset nextEpoch = .ok first)
  (beginOk : computeTimeAtSlotMs config genesisTimeMs first = .ok begin)
  (covers : HonestHeadsCover (e := e) origin (e.world n).time (begin.toNat + 1))
  -- The caller and receiver events are both by the limit, in either order.
  (callBound : (e.world n).time ≤ time) (byTime : (e.world k).time ≤ time)
  -- The receiver is up to date, and its justified checkpoint is of the target epoch.
  (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
    ((e.world k).state w))
  (sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = target.epoch)
include anchored start anchorSlot anchorBoundary slots fits windows params roots absent genesis pre
  storeBound enough terminal caller receiver headOk check targetOk reserved afterAnchor callOk
  callBeginOk atCall originEpochOk descends nextOk firstOk beginOk covers callBound byTime
  ready sameEpoch

/-- By `time`, an up-to-date honest receiver justified at the target epoch has the call's target.

Otherwise two honest stores collide on a block, or give cross-store justified evidence.

The honest call is at a slot start and passes the no-conflict test.

Its target's epoch is after the anchor's justified epoch.

It assumes origin coverage, the reserved count, the pin and held states before the next fork. -/
theorem Execution.justified_eq_currentTarget_of_noConflictingCheckpoint
    (early : HeldStatesBeforeUpgrade (e := e) time)
    (pins : JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch margin 0 time) :
    ((e.world k).state w).justifiedCheckpoint = target ∨ HonestCollision (e := e) time ∨
      CrossStoreJustifiedEvidence (e := e) pre time := by
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases e.selectedCheckpointsAgree_or_evidence anchored start anchorSlot roots absent params
      genesis pre early enough terminal with selected | evidence
  swap
  · exact .inr (.inr evidence)
  left
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated pre genesis
  have reached := fun i a (ha : a ∈ J) =>
    e.reachable (fun b hb => (start b hb) ▸ Store.Reachable.anchor anchored) i a ha
  have sr := reached n u caller
  -- The checkpoint is the target, or an honest duty after the call votes for it.
  rcases Execution.target_or_later_duty_of_noConflictingCheckpoint anchored start anchorSlot
      sound fits windows params roots storeBound agree selected pins caller receiver headOk check
      targetOk reserved afterAnchor callOk callBeginOk atCall callBound byTime ready sameEpoch with
    eq | ⟨v, honest, j, data, duty, dataTarget, low, high⟩
  · exact eq
  have read : ((e.world n).state u).getCheckpointBlock head.root target.epoch =
      .ok target.root := by
    obtain ⟨_, _, -, read, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
    exact read
  have jBound : (e.world j).time ≤ time := by omega
  have dataEpoch : data.target.epoch = target.epoch := by rw [dataTarget, sameEpoch]
  -- The duty's slot is of the target epoch, so before the next epoch's first slot.
  have dutyCopy := duty
  obtain ⟨_, -, deadline, -, -, made, -⟩ := dutyCopy
  obtain ⟨_, _, _, _, _, _, _, _, dataOk⟩ := made
  have slotOfEpoch := target_epoch_eq_of_getAttestationData dataOk
  have slotLt : data.slot < first := by
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have epochNat := congrArg UInt64.toNat (dataEpoch.symm.trans slotOfEpoch)
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
    simp only [UInt64.toNat_one] at nextNat
    rw [UInt64.lt_iff_toNat_lt, firstNat, nextNat, epochNat]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) params.slots
  -- The duty's deadline plus the delay is by the start of that slot, so the duty is covered.
  have covered : (e.world j).time + Δ ≤ begin.toNat :=
    fits.deadline_add_le deadline (computeSlotAtTimeMs_computeTimeAtSlotMs slots beginOk) slotLt
  -- The receiver holds its justified block.
  obtain ⟨justifiedBlock, justifiedKnown⟩ := (reached k w receiver).checkpoint_held sound
    (UInt64.le_of_eq anchorSlot) params.slots (by have := params.roots; omega)
    (Execution.anchor_stateRoot_nonzero anchored start roots receiver byTime)
    (checkpoint := ((e.world k).state w).justifiedCheckpoint) (by simp)
  have checkpointKnown : ((e.world k).state w).blocks[data.target.root]? = some justifiedBlock := by
    rw [dataTarget]
    exact justifiedKnown
  -- The signer reads the duty's target on a head above the origin.
  obtain ⟨signerHead, supports, signerRead⟩ := signerHead_of_duty anchored start anchorSlot
    anchorBoundary roots covers honest receiver duty (by omega) (by omega) jBound checkpointKnown
  -- The caller's target read carries to that head at the target epoch.
  have sv := reached j v honest
  obtain ⟨originBlock, originHeld⟩ := Store.held_of_isAncestor descends
  have originEpoch : computeEpochAtSlot preset originBlock.slot = target.epoch := by
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr originHeld, bind, Except.bind, pure,
      Except.pure] using originEpochOk
  have carried := Store.getCheckpointBlock_of_shared_origin sr sv anchorSlot
    (agree u caller v honest n j callBound jBound) read originHeld descends originEpoch supports
  rw [dataEpoch] at signerRead
  have rootEq := Except.ok.inj (signerRead.symm.trans carried)
  rw [← dataTarget]
  cases data_target : data.target
  cases target
  simp only [data_target] at dataEpoch rootEq
  simp only [dataEpoch, rootEq]

end

end EthLib.Consensus.Models.Network
