module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetVotes
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.IncludedVotes
import EthLib.Consensus.Proofs.ForkChoice.RealizedJustification
import EthLib.Consensus.Proofs.ForkChoice.SiblingCap
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Root viability: the confirmed root in the filtered tree

An accepted current-target test has honest signers with two thirds of the head state's balance.

At a later time, a confirmed root is in the filtered tree of an up-to-date honest store above it.

Otherwise two honest stores collide on a block, or accountable-safety evidence holds.

The honest count, the coverage of honest heads and the caller's later head reads are assumed.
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

/-- At every event at the given time, an up-to-date store of the caller reads a head. -/
def CallerHeadAt (u : ValidatorIndex) (begin : ℕ) : Prop :=
  ∀ k, (e.world k).time = begin →
    UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u) →
    ∃ hd : ForkChoiceNode, ((e.world k).state u).getHead config fork = .ok hd

/-- The rollover read for the current target of a call's head, at every rollover up to `last`.

The confirmed root's viability step reads it, so that it can name the target's honest voters. -/
def CallRolloverRead (u : ValidatorIndex) (n : ℕ) (head : Root) (last : ℕ) : Prop :=
  ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
    ((e.world n).state u).getCurrentTarget config fork head = .ok target →
    addChecked target.epoch 1 = .ok nextEpoch →
    computeStartSlotAtEpoch preset nextEpoch = .ok first →
    computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
    begin.toNat ≤ last →
    CallerHeadAt (e := e) u begin.toNat

/-- Each accepted root has a recent realized justification in its own stored post-state.

It restricts the runs in scope: the rule does not check it. -/
def AcceptedRealizedRecent (store : Store preset) (fork : Fork) (roots : List Root) : Prop :=
  ∀ root ∈ roots, ∃ (block : ForkedBeaconBlock preset) (state : BeaconState preset fork),
    store.blocks[root]? = some block ∧ store.blockStates[root]? = some ⟨fork, state⟩ ∧
    (computeEpochAtSlot preset block.slot).toNat ≤
      state.currentJustifiedCheckpoint.epoch.toNat + 1

/-- Each accepted root of an earlier epoch is realized as justified by the head's stored state.

It restricts the runs in scope: the rule does not check it. -/
def AcceptedRealizedHead (store : Store preset) (fork : Fork) (config : Config) (head : Root)
    (roots : List Root) : Prop :=
  ∀ root ∈ roots, ∀ epoch (block : ForkedBeaconBlock preset),
    store.getCurrentStoreEpoch config = .ok epoch → store.blocks[root]? = some block →
    computeEpochAtSlot preset block.slot < epoch →
    ∃ headState : BeaconState preset fork, store.blockStates[head]? = some ⟨fork, headState⟩ ∧
      store.isAncestor fork ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true ∧
      computeEpochAtSlot preset block.slot ≤ headState.currentJustifiedCheckpoint.epoch

/-- A target with an honest quorum at a call is included by the start of the epoch after next.

This is the adapter of Assumption 3 of arXiv 2405.00549v4 §4.2 to counted votes.

It is a premise on the network, and it differs from that assumption in four ways.

Each difference is noted above the line that states it. -/
def TargetIncluded (limit : ℕ) : Prop :=
  ∀ u ∈ J, ∀ q n, q ≤ n → (e.world n).time ≤ limit →
    ∀ (head : ForkChoiceNode) state total target, ∀ voters : Finset ValidatorIndex,
    ((e.world q).state u).getHead config fork = .ok head →
    ((e.world q).state u).getPulledUpHeadState config head.root = .ok ⟨fork, state⟩ →
    ((e.world q).state u).getCurrentTarget config fork head.root = .ok target →
    getTotalActiveBalance state = .ok total →
    ((e.world q).state u).getCurrentStoreEpoch config = .ok target.epoch →
    ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch →
    -- First difference: the quorum is honest voters with two thirds of the active balance.
    --
    -- That balance is the one of the pulled-up head state.
    2 * total.toNat ≤ 3 * stake (fun v => balanceAt state v.toNat) voters →
    ∀ next first begin, addChecked target.epoch 1 = .ok next →
    computeStartSlotAtEpoch preset next = .ok first →
    computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
    -- Second difference: each of them sent a vote for the target, with any source.
    (∀ v ∈ voters, v ∈ J ∧ SignsTarget e v target (begin.toNat - 1)) →
    ∀ w ∈ J, ∀ k current, (e.world k).time ≤ limit → (e.world n).time ≤ (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok current →
      target.epoch.toNat + 2 ≤ current.toNat →
      ∀ root rootEpoch, ((e.world k).state w).getBlockEpoch root = .ok rootEpoch →
      rootEpoch ≤ target.epoch →
      ((e.world k).state w).getCheckpointBlock fork root target.epoch = .ok target.root →
      -- Third difference: the target stays canonical from the confirming call to the receiver.
      --
      -- It stays canonical only over that span, not through epoch E + 1.
      HonestHeadsCover (e := e) root (e.world n).time (e.world k).time →
      -- Fourth difference: the conclusion is a held seed above the block, of epoch E or E + 1.
      --
      -- The seed reads the target.
      (∃ (seed : Root) (seedBlock : ForkedBeaconBlock preset) (seedState : BeaconState preset fork),
        ((e.world k).state w).blocks[seed]? = some seedBlock ∧
        ((e.world k).state w).blockStates[seed]? = some ⟨fork, seedState⟩ ∧
        ((e.world k).state w).isAncestor fork ⟨seed, .pending⟩ ⟨root, .pending⟩ = .ok true ∧
        target.epoch ≤ computeEpochAtSlot preset seedBlock.slot ∧
        (computeEpochAtSlot preset seedBlock.slot).toNat < target.epoch.toNat + 2 ∧
        getBlockRoot seedState target.epoch = .ok target.root ∧
        -- The seed has a realized justification at E or later, or holds the voters' target votes.
        --
        -- So the votes for the target of E count by the end of E + 1.
        --
        -- Receivers of E + 2 see them.
        (target.epoch ≤ seedState.currentJustifiedCheckpoint.epoch ∨
          (∃ altair : .altair ≤ fork, ∀ v ∈ voters,
            TargetFlagAt (recentParticipation seedState altair
              (decide (computeEpochAtSlot preset seedBlock.slot = target.epoch))) v.toNat) ∨
          ∃ before : fork < .altair, ∀ v ∈ voters,
            ∃ pending ∈ recentPending seedState before
                (decide (computeEpochAtSlot preset seedBlock.slot = target.epoch)),
              pending.data.target = target ∧
              ∃ indices, getPendingAttestingIndices config seedState pending = .ok indices ∧
                v ∈ indices)) ∨
        -- The seed reads the call's block at the target root.
        --
        -- So two honest stores may collide instead.
        HonestCollision (e := e) limit

/-- Two honest stores agree on an epoch's active validators below a common origin of the epoch. -/
private theorem active_eq_of_common_origin
    -- An anchor store.
    {anchor : Store preset}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The caller `u` is honest.
    {u w : ValidatorIndex} (caller : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {n k : ℕ}
    -- The caller's and the receiver's stores agree on the blocks that both hold.
    (same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right)
    {origin : Root} {originBlock otherOrigin : ForkedBeaconBlock preset}
    -- The caller holds the block `originBlock` at `origin`.
    (originKnown : ((e.world n).state u).blocks[origin]? = some originBlock)
    -- The receiver holds a block at `origin` too.
    (otherKnown : ((e.world k).state w).blocks[origin]? = some otherOrigin)
    {countHead otherHead : Root} {countState otherState : BeaconState preset fork}
    -- The caller reads the pulled-up state `countState` of `countHead`.
    (countRead :
      ((e.world n).state u).getPulledUpHeadState config countHead = .ok ⟨fork, countState⟩)
    -- The receiver reads the stored state `otherState` of `otherHead`.
    (otherRead : ((e.world k).state w).blockState fork otherHead = .ok otherState)
    -- In the caller's store, `countHead` descends from the origin.
    (countDescends : ((e.world n).state u).isAncestor fork ⟨countHead, .pending⟩
      ⟨origin, .pending⟩ = .ok true)
    -- In the receiver's store, `otherHead` descends from the origin.
    (otherDescends : ((e.world k).state w).isAncestor fork ⟨otherHead, .pending⟩
      ⟨origin, .pending⟩ = .ok true) :
    -- Both states have the same active validators in the epoch of the origin block.
    getActiveValidatorIndices countState (computeEpochAtSlot preset originBlock.slot) =
      getActiveValidatorIndices otherState (computeEpochAtSlot preset originBlock.slot) := by
  have reached := e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) n u
    caller
  have reachedOther := e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored)
    k w receiver
  have sameOrigin := same origin originBlock otherOrigin originKnown otherKnown
  subst otherOrigin
  obtain ⟨originBlock, rfl⟩ := reached.block_of_fork originKnown
  obtain ⟨common, commonHeld, anchorCommon, _⟩ := reached.blockStatesFromParents originKnown
  obtain ⟨commonOther, commonOtherHeld, _, _⟩ := reachedOther.blockStatesFromParents otherKnown
  have sameState := e.blockStates_eq anchored (start u caller)
    (start w receiver) same commonHeld commonOtherHeld
  subst commonOther
  have originSlot : common.slot = originBlock.slot := by
    by_cases isAnchor : originBlock = anchorBlock
    · rw [anchorCommon isAnchor, isAnchor, anchorSlot]
    · exact (reached.blockState_header originKnown commonHeld isAnchor).1
  have fixed : computeEpochAtSlot preset originBlock.slot ≤ activityFixedEpoch common := by
    rw [← originSlot]
    exact getCurrentEpoch_le_activityFixedEpoch common
  have count := countRead
  simp only [Store.getPulledUpHeadState, bind_ok_iff] at count
  obtain ⟨⟨rawFork, raw⟩, rawOk, epoch, epochOk, rest⟩ := count
  have rawHeld := Store.forkedBlockState_ok_iff.mp rawOk
  have sameFork : rawFork = fork := reached.fork_of_blockState rawHeld
  subst rawFork
  obtain ⟨countReached, countWalk, countRoot⟩ :=
    Store.getAncestor_of_isAncestor originKnown countDescends
  have run := reached.runKept_of_getAncestor (UInt64.le_of_eq anchorSlot) countWalk
    rawHeld (countRoot ▸ commonHeld)
  have pulled : RunKept raw countState := by
    split at rest
    · obtain ⟨first, _, processed⟩ := bind_ok_iff.mp rest
      exact runKept_processSlots (processSlotsAcross_same (mapError_ok_iff.mp processed))
    · simp only [pure, Except.pure, Except.ok.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq,
        true_and] at rest
      subst rest
      exact RunKept.refl _
  obtain ⟨otherReached, otherWalk, otherRoot⟩ :=
    Store.getAncestor_of_isAncestor otherKnown otherDescends
  have otherRun := reachedOther.runKept_of_getAncestor (UInt64.le_of_eq anchorSlot) otherWalk
    (Store.blockState_ok_iff.mp otherRead) (otherRoot ▸ commonOtherHeld)
  exact ((run.trans pulled).active.getActiveValidatorIndices_eq fixed).trans
    (otherRun.active.getActiveValidatorIndices_eq fixed).symm

/-- A store read at a slot start reads each later slot start of the model's clock. -/
private theorem slot_at_later_start
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- A validator, two event counts, two slots and their start times.
    {u : ValidatorIndex} {n k : ℕ} {reference later : Slot} {referenceBegin begin : UInt64}
    -- After `n` events, the store of `u` reads the current slot `reference`.
    (referenceSlot : ((e.world n).state u).getCurrentSlot config = .ok reference)
    -- The slot `reference` starts at `referenceBegin`.
    (referenceOk : computeTimeAtSlotMs config genesisTimeMs reference = .ok referenceBegin)
    -- The time after `n` events is `referenceBegin`.
    (referenceTime : (e.world n).time = referenceBegin.toNat)
    -- The store of `u` is up to date after `n` events.
    (referenceReady : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The slot `later` starts at `begin`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs later = .ok begin)
    -- The time after `k` events is `begin`.
    (atTime : (e.world k).time = begin.toNat)
    -- The store of `u` is up to date after `k` events.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u)) :
    -- After `k` events, the store of `u` reads the current slot `later`.
    ((e.world k).state u).getCurrentSlot config = .ok later := by
  have common : ((e.world k).state u).genesisTimeMs = ((e.world n).state u).genesisTimeMs := by
    rw [(e.clock_bounds u k).1, (e.clock_bounds u n).1]
  have referenceClock : ((e.world n).state u).timeMs = referenceBegin :=
    UInt64.toNat_inj.mp (referenceReady.1.trans referenceTime)
  have offset := genesis_offset_of_slot_start slots referenceOk
    (by simpa only [Store.getCurrentSlot, referenceClock] using mapError_ok_iff.mp referenceSlot)
  have clock : ((e.world k).state u).timeMs = begin :=
    UInt64.toNat_inj.mp (ready.1.trans atTime)
  unfold Store.getCurrentSlot
  rw [common, clock]
  exact mapError_ok_iff.mpr (slot_at_start_of_genesis_offset slots beginOk offset)

/-- An active counted voter has a duty in the epoch, read from the window of a later head. -/
private theorem duty_of_active
    -- An anchor store and a time bound.
    {anchor : Store preset} {time : ℕ}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- From Gloas, up to `time`, the held states of honest stores have registries within the limit.
    (registries : .glamsterdam ≤ fork → ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      HeldRegistriesWithinLimit ((e.world k).state w) fork)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (retained : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n k : ℕ}
    -- The later read, after `k` events, is at `time` or before.
    (kBound : (e.world k).time ≤ time)
    -- The caller's stores after `n` and after `k` events agree on the blocks that both hold.
    (same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state u).blocks[r]? = some right → left = right)
    {origin : Root} {originBlock : ForkedBeaconBlock preset}
    -- After `n` events, the caller holds the block `originBlock` at `origin`.
    (originKnown : ((e.world n).state u).blocks[origin]? = some originBlock)
    {epoch next : Epoch} {first boundary last : Slot}
    -- The origin block is in the epoch `epoch`.
    (originEpoch : computeEpochAtSlot preset originBlock.slot = epoch)
    -- The epoch after it is `next`.
    (nextOk : addChecked epoch 1 = .ok next)
    -- The first slot of `epoch` is `first`.
    (firstOk : computeStartSlotAtEpoch preset epoch = .ok first)
    -- The first slot of `next` is `boundary`.
    (boundaryOk : computeStartSlotAtEpoch preset next = .ok boundary)
    -- The slot before `boundary` is `last`.
    (lastOk : subChecked boundary 1 = .ok last)
    {countHead : Root} {state : BeaconState preset fork}
    -- After `n` events, the caller reads the pulled-up state `state` of `countHead`.
    (countRead : ((e.world n).state u).getPulledUpHeadState config countHead = .ok ⟨fork, state⟩)
    -- After `n` events, the caller's current epoch is `epoch`.
    (epochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch)
    -- In the caller's store after `n` events, `countHead` descends from the origin.
    (countDescends : ((e.world n).state u).isAncestor fork ⟨countHead, .pending⟩
      ⟨origin, .pending⟩ = .ok true)
    {hd : ForkChoiceNode}
    -- After `k` events, the caller's head is `hd`.
    (headOk : ((e.world k).state u).getHead config fork = .ok hd)
    -- After `k` events, the caller's current slot is `boundary`.
    (slotOk : ((e.world k).state u).getCurrentSlot config = .ok boundary)
    -- That head descends from the origin.
    (descends : ((e.world k).state u).isAncestor fork hd ⟨origin, .pending⟩ = .ok true)
    -- The voter `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J)
    -- It is active in the current epoch of `state`.
    (active : v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) :
    -- The assignment puts `v` in the committee `index` at that slot.
    ∃ slot index, first ≤ slot ∧ slot ≤ last ∧ assignment.committee v slot = some index := by
  have forwardN := e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored) n u caller
  have forwardK := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k u caller
  have pendingDescends := descends
  rw [Store.isAncestor_getHead_root headOk] at pendingDescends
  obtain ⟨otherOrigin, otherKnown⟩ := Store.held_of_isAncestor descends
  obtain ⟨headState, headStateOk⟩ := headState_of_descends forwardK otherKnown pendingDescends
  have activeEq := active_eq_of_common_origin anchored start anchorSlot caller caller
    same originKnown otherKnown countRead headStateOk countDescends pendingDescends
  rw [originEpoch] at activeEq
  have stateEpoch := forwardN.pulledUpHeadState_epoch positive epochOk countRead
  have activeAt : v ∈ getActiveValidatorIndices headState epoch := by
    rw [← activeEq, ← stateEpoch]
    exact List.mem_toFinset.mp active
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  have lastPos := (subChecked_ok_iff.mp lastOk).1
  simp only [UInt64.toNat_one] at nextNat lastNat lastPos
  have past : last < boundary := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The head state's registry is within the limit: by its type before Gloas, held from Gloas.
  have within : headState.RegistryWithinLimit := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact (registries gloas u caller k kBound) _ _ (Store.blockState_ok_iff.mp headStateOk)
    · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) headState
  obtain ⟨participants, read⟩ := Store.getCommitteesBetweenSlots_exists (first := first) fit
    (Store.blockState_ok_iff.mp headStateOk) within slotOk past
  have member := Store.mem_getCommitteesBetweenSlots_of_active fit.valid positive read
    (Store.blockState_ok_iff.mp headStateOk)
    (by omega) (by rw [← nextNat, ← boundaryNat]; omega) activeAt
  have epochBoundary := computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr positive) boundaryOk
  have epochFirst := computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr positive) firstOk
  obtain ⟨slot, index, low, high, duty⟩ := (windows u caller k kBound hd boundary first last
    participants headOk slotOk past (fun found foundOk => by
      have le := forwardK.forwardReachable.headState_epoch_le slotOk foundOk
      rw [epochBoundary] at le
      rw [epochFirst]
      omega) read v honest).mp member
  exact ⟨slot, index, low, high, duty⟩

/-- A counted voter with a duty from the call's slot to the end of the epoch signs the target. -/
private theorem signs_of_duty
    -- An anchor store, a delay and a time bound.
    {anchor : Store preset} {Δ time : ℕ}
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest duties due by `time` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) time)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    {head : ForkChoiceNode} {target : Checkpoint} {origin : Root}
    {originBlock : ForkedBeaconBlock preset}
    -- The caller holds the block `originBlock` at `origin`.
    (originKnown : ((e.world n).state u).blocks[origin]? = some originBlock)
    -- The origin block is in the target's epoch.
    (originEpoch : computeEpochAtSlot preset originBlock.slot = target.epoch)
    -- In the caller's store, the head descends from the origin.
    (descends : ((e.world n).state u).isAncestor fork ⟨head.root, .pending⟩ ⟨origin, .pending⟩ =
      .ok true)
    -- The checkpoint block of the head at the target's epoch is the target's root.
    (targetRead : ((e.world n).state u).getCheckpointBlock fork head.root target.epoch =
      .ok target.root)
    {first boundary : Slot} {begin : UInt64}
    -- The first slot of the target's epoch is `first`.
    (firstOk : computeStartSlotAtEpoch preset target.epoch = .ok first)
    -- The slot `boundary` starts at `begin`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs boundary = .ok begin)
    -- The time `begin` is at most `time`.
    (bounded : begin.toNat ≤ time)
    {current : Slot} {callBegin : UInt64}
    -- The call's slot `current` starts at `callBegin`.
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs current = .ok callBegin)
    -- The call happens after `n` events, at the start of `current`.
    (atCall : (e.world n).time = callBegin.toNat)
    -- Every up-to-date honest head descends from the origin from the call until before `begin`.
    (covers : HonestHeadsCover (e := e) origin (e.world n).time begin.toNat)
    -- The voter `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {slot : Slot} {index : CommitteeIndex}
    -- The duty's slot is `current` or later.
    (after : current ≤ slot)
    -- The duty's slot is before `boundary`.
    (high : slot < boundary)
    -- The duty's slot is in the target's epoch.
    (slotEpoch : computeEpochAtSlot preset slot = target.epoch)
    -- The assignment puts `v` in the committee `index` at that slot.
    (duty : assignment.committee v slot = some index) :
    -- The voter signs a vote for the target in a message sent by the time `begin - 1`.
    SignsTarget e v target (begin.toNat - 1) := by
  -- The voter's head is above the origin in the target's epoch, so its walk reads the target.
  have ⟨anchored, anchorSlot, anchorAtBoundary, start⟩ := anchorCtx
  obtain ⟨due, dueOk⟩ := fits.1
  have highNat := UInt64.lt_iff_toNat_lt.mp high
  have nextSlotOk : addChecked slot 1 = .ok (slot + 1) :=
    addChecked_of_lt (by have := boundary.toNat_lt; simp only [UInt64.toNat_one]; omega)
  have nextLe : slot + 1 ≤ boundary := UInt64.le_iff_toNat_le.mpr (by
    rw [(addChecked_ok_iff.mp nextSlotOk).2]
    simp only [UInt64.toNat_one]
    omega)
  obtain ⟨following, followingOk, -, followingLe⟩ := exists_timeAtSlotMs_of_le nextLe beginOk
  obtain ⟨slotStart, slotStartOk, -, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt high) beginOk
  have deadlineOk : IsAttestationDeadline fork config genesisTimeMs slot
      (slotStart.toNat + due.toNat) := ⟨slotStart, due, slotStartOk, dueOk, rfl⟩
  have before := fits.before_boundary nextSlotOk slotStartOk followingOk deadlineOk
  have followingNat := UInt64.le_iff_toNat_le.mp followingLe
  obtain ⟨callBegin', callBeginOk', -, callLe⟩ := exists_timeAtSlotMs_of_le after slotStartOk
  rw [callBeginOk, Except.ok.injEq] at callBeginOk'
  subst callBegin'
  have callNat := UInt64.le_iff_toNat_le.mp callLe
  have started : e.startTime ≤ (e.world n).time := by
    have := e.monotone_time (Nat.zero_le n)
    simpa [Execution.world_zero, World.initial] using this
  obtain ⟨k, attestation, indexed, vote, -⟩ := votes v honest slot index _ duty deadlineOk
    (by omega) (by omega)
  have inSlot := fits.due_lt_slot nextSlotOk slotStartOk followingOk dueOk
  obtain ⟨-, dataEpoch, hv, -, hvOk, -, rootEq, -⟩ :=
    vote.data_head anchored (UInt64.le_of_eq anchorSlot) start honest deadlineOk dueOk inSlot
  have kTime := vote.atTime
  have kBound : (e.world k).time ≤ time := by omega
  have dataTarget := vote.data_target anchored anchorSlot anchorAtBoundary start honest
    (nonzero v honest k kBound)
  -- At the duty the voter's head descends from the origin.
  have descendsV := covers (e.world k).time (by omega) (by omega) v honest k hv rfl
    (by rw [kTime]; exact vote.upToDate) hvOk
  rw [Store.isAncestor_getHead_root hvOk] at descendsV
  obtain ⟨originBlockV, originKnownV⟩ := Store.held_of_isAncestor descendsV
  have nBound : (e.world n).time ≤ time := by omega
  have sameBlock := agree v honest u caller k n kBound nBound origin originBlockV originBlock
    originKnownV originKnown
  subst originBlockV
  -- The caller's target is the origin's walk to the epoch's first slot.
  have firstLe : first ≤ originBlock.slot := UInt64.le_iff_toNat_le.mpr (by
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have epochNat := congrArg UInt64.toNat originEpoch
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
    rw [firstNat, ← epochNat]
    exact Nat.div_mul_le_self _ _)
  obtain ⟨atOrigin, walk, originRoot⟩ := Store.getAncestor_of_isAncestor originKnown descends
  have read := targetRead
  simp only [Store.getCheckpointBlock, firstOk, Except.mapError, bind, Except.bind] at read
  have through := Store.getAncestor_trans firstLe walk
  rw [through] at read
  obtain ⟨atFirst, atFirstOk, atFirstRoot⟩ :
      ∃ x, ((e.world n).state u).getAncestor fork atOrigin first = .ok x ∧ x.root =
          target.root := by
    revert read
    cases ((e.world n).state u).getAncestor fork atOrigin first <;>
      simp [pure, Except.pure]
  -- The walk from the origin's pending node reaches the same root.
  obtain ⟨reached, reachedOk, reachedRoot⟩ := Store.getAncestor_pending_root atFirstOk
  rw [originRoot] at reachedOk
  rw [atFirstRoot] at reachedRoot
  have reachedU := e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) n u
    caller
  have reachedV := e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) k v
    honest
  have aboveAnchor := le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorAtBoundary
    (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) originKnown) (originEpoch ▸ firstOk)
  have walkV := Store.getAncestor_of_same_blocks reachedV
    (fun r b c found found' => agree u caller v honest n k nBound kBound r b c found found')
    aboveAnchor ⟨originBlock, originKnownV⟩ reachedOk
  have readV : ((e.world k).state v).getCheckpointBlock fork origin target.epoch =
      .ok target.root := by
    simp [Store.getCheckpointBlock, firstOk, Except.mapError, bind, Except.bind, walkV,
      reachedRoot, pure, Except.pure]
  have hvRead := Store.getCheckpointBlock_of_isAncestor originKnownV descendsV firstOk
    firstLe readV
  rw [← rootEq, ← slotEpoch, ← dataEpoch, dataTarget] at hvRead
  have rootSame := Except.ok.inj hvRead
  have targetEq : attestation.data.target = target := by
    have epochSame : attestation.data.target.epoch = target.epoch := dataEpoch.trans slotEpoch
    calc attestation.data.target
        = ⟨attestation.data.target.epoch, attestation.data.target.root⟩ := rfl
      _ = ⟨target.epoch, target.root⟩ := by rw [epochSame, rootSame]
      _ = target := rfl
  obtain ⟨sent, member⟩ := vote.signed_sent anchored start honest
  have succTime : (e.world (k + 1)).time = (e.world k).time := by
    simp [Execution.world_succ, vote.sends, World.apply]
  exact ⟨k + 1, by omega, _, sent, _, member, targetEq⟩

/-- An accepted current-target test has active honest signers with 2/3 of the active balance. -/
theorem Execution.honestTargetVotes_signed_of_checked
    -- An anchor store, a delay, a time bound and a margin.
    {anchor : Store preset} {Δ time : ℕ}
    {margin : ℕ}
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (retained : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, up to `time`, the held states of honest stores have registries within the limit.
    (registries : .glamsterdam ≤ fork → ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      HeldRegistriesWithinLimit ((e.world k).state w) fork)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e time)
    -- Honest duties due by `time` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) time)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) time)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- After `n` events, the caller's store is up to date.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The call happens at the start of the caller's current slot.
    (atSlotStart : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {head : ForkChoiceNode} {target : Checkpoint} {origin : Root} {first : Slot}
    {nextEpoch : Epoch} {begin : UInt64}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- The current-target test accepts the head.
    (justified : ((e.world n).state u).willCurrentTargetBeJustified config fork
      head.root = .ok true)
    -- The assumed honest count for the head holds, measured in its pulled-up state.
    (count : HonestTargetVotes e margin u n head.root)
    -- The current target in the chain of the head is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config fork head.root = .ok target)
    -- The next fork, if any, starts after the epoch of the target.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, target.epoch.toNat < next.2.toNat)
    -- The block `origin` is in the target's epoch.
    (originEpochOk : ((e.world n).state u).getBlockEpoch origin = .ok target.epoch)
    -- In the caller's store, the head descends from the origin.
    (descends : ((e.world n).state u).isAncestor fork ⟨head.root, .pending⟩ ⟨origin, .pending⟩ =
      .ok true)
    -- The epoch after the target's is `nextEpoch`.
    (nextOk : addChecked target.epoch 1 = .ok nextEpoch)
    -- The first slot of `nextEpoch` is `first`.
    (firstOk : computeStartSlotAtEpoch preset nextEpoch = .ok first)
    -- The slot `first` starts at `begin`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs first = .ok begin)
    -- The time `begin` is at most `time`.
    (bounded : begin.toNat ≤ time)
    -- Every up-to-date honest head descends from the origin from the call through `begin`.
    (covers : HonestHeadsCover (e := e) origin (e.world n).time (begin.toNat + 1))
    -- At `begin`, every up-to-date store of the caller reads a head.
    (rollover : CallerHeadAt (e := e) u begin.toNat) :
    -- Either a state, a total and a set of voters exist.
    (∃ (state : BeaconState preset fork) (total : Gwei) (voters : Finset ValidatorIndex),
      -- The pulled-up state of the head is `state`.
      ((e.world n).state u).getPulledUpHeadState config head.root = .ok ⟨fork, state⟩ ∧
      -- The total active balance of `state` is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- Twice the total plus the margin is at most three times the stake of the voters.
      2 * total.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters ∧
      -- It signs the target by the time `begin - 1`, before the next epoch.
      ∀ v ∈ voters, v ∈ J ∧ v ∈ activeVoters state ∧ SignsTarget e v target (begin.toNat - 1)) ∨
      -- Or two honest stores collide on a root by `time`.
      HonestCollision (e := e) time := by
  have ⟨anchored, anchorSlot, anchorAtBoundary, start⟩ := anchorCtx
  rcases Store.blocks_agree_or_collision
      (fun i : ValidatorIndex × ℕ => (e.world i.2).state i.1)
      (fun i => i.1 ∈ J ∧ (e.world i.2).time ≤ time) with agreeAll | collision
  rotate_left
  · obtain ⟨⟨a, i⟩, ⟨ha, hi⟩, ⟨b, j⟩, ⟨hb, hj⟩, r, evidence, searched⟩ := collision
    exact .inr ⟨a, ha, b, hb, i, j, hi, hj, r, evidence, searched⟩
  have agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right :=
    fun a ha b hb i j hi hj => agreeAll (a, i) ⟨ha, hi⟩ (b, j) ⟨hb, hj⟩
  have positive := fit.positive
  refine .inl ?_
  obtain ⟨callSlot, callBegin, callSlotOk, callBeginOk, atCall⟩ := atSlotStart
  obtain ⟨stateFork, state, total, target', slot, epochStart, lastCall, participants, voters,
    stateOk, totalOk, targetOk', slotOk, epochOk, epochStartOk, lastCallOk, participantsOk,
    targetRead, members, bound⟩ := quorum_of_current_target count justified
  -- No upgrade falls at or before the epoch of the target, so the state is at the rules fork.
  have sameFork : stateFork = fork := (e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored) n u caller)
      |>.pulledUpHeadState_fork_of_epoch positive forkWindow
        (by
          obtain ⟨_, _, epochOk, -, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
          exact epochOk) stateOk
  subst stateFork
  rw [targetOk, Except.ok.injEq] at targetOk'
  subst target'
  rw [callSlotOk, Except.ok.injEq] at slotOk
  subst slot
  have slotEpoch : computeEpochAtSlot preset callSlot = target.epoch := by
    simpa only [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure,
      Except.pure, Except.ok.injEq] using epochOk
  rw [slotEpoch] at epochStartOk
  obtain ⟨originBlock, originKnown, originEpoch⟩ :
      ∃ b, ((e.world n).state u).blocks[origin]? = some b ∧
        computeEpochAtSlot preset b.slot = target.epoch := by
    simp only [Store.getBlockEpoch, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at originEpochOk
    obtain ⟨b, bOk, bEpoch⟩ := originEpochOk
    exact ⟨b, Store.block_ok_iff.mp bOk, bEpoch⟩
  -- Slot arithmetic: the call is before the boundary, and the boundary is positive.
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have epochStartNat := (computeStartSlotAtEpoch_ok_iff.mp epochStartOk).2
  simp only [UInt64.toNat_one] at nextNat
  have epochNat := congrArg UInt64.toNat slotEpoch
  simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
  have callBelow : callSlot < first := UInt64.lt_iff_toNat_lt.mpr (by
    have bound := Nat.lt_mul_div_succ callSlot.toNat positive
    rw [epochNat, Nat.mul_comm, ← nextNat, ← firstNat] at bound
    exact bound)
  have callBefore : (e.world n).time < begin.toNat := by
    obtain ⟨offset, offsetOk, summed⟩ := bind_ok_iff.mp callBeginOk
    obtain ⟨otherOffset, otherOffsetOk, otherSummed⟩ := bind_ok_iff.mp beginOk
    have a := (mulChecked_ok_iff.mp offsetOk).2
    have b := (addChecked_ok_iff.mp summed).2
    have c := (mulChecked_ok_iff.mp otherOffsetOk).2
    have d := (addChecked_ok_iff.mp otherSummed).2
    have strict := Nat.mul_lt_mul_of_pos_right
      (UInt64.lt_iff_toNat_lt.mp callBelow) (UInt64.lt_iff_toNat_lt.mp slots)
    rw [atCall]
    omega
  have firstPos : 1 ≤ first := UInt64.le_iff_toNat_le.mpr (by
    have := UInt64.lt_iff_toNat_lt.mp callBelow
    simp only [UInt64.toNat_one]
    omega)
  have lastOk : subChecked first 1 = .ok (first - 1) :=
    subChecked_ok_iff.mpr ⟨firstPos, UInt64.toNat_sub_of_le _ _ firstPos⟩
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  simp only [UInt64.toNat_one] at lastNat
  -- The caller's rollover event at the boundary.
  have started : e.startTime ≤ (e.world n).time := by
    have := e.monotone_time (Nat.zero_le n)
    simpa [Execution.world_zero, World.initial] using this
  obtain ⟨k, atK, readyK⟩ := (prompt u caller first begin beginOk (by omega) bounded).1
  obtain ⟨hd, hdOk⟩ := rollover k atK readyK
  have slotK := slot_at_later_start slots callSlotOk callBeginOk atCall upToDate beginOk atK
    readyK
  have nBound : (e.world n).time ≤ time := by omega
  have kBound : (e.world k).time ≤ time := by omega
  have hdDescends := covers (e.world k).time (by omega) (by omega) u caller k hd rfl readyK hdOk
  refine ⟨state, total, voters, stateOk, totalOk, bound, fun v member => ⟨(members v member).1,
    (members v member).2.1, ?_⟩⟩
  obtain ⟨honest, active, signed | unseen⟩ := members v member
  · obtain ⟨j, before, rest⟩ := signed
    exact ⟨j, by omega, rest⟩
  · obtain ⟨dutySlot, index, low, high, duty⟩ := duty_of_active anchored start anchorSlot
      positive registries retained windows fit caller kBound
      (agree u caller u caller n k nBound kBound) originKnown originEpoch nextOk epochStartOk
      firstOk lastOk stateOk epochOk descends hdOk slotK hdDescends honest active
    have after := duty_after_call anchored start positive retained windows caller nBound headOk
      callSlotOk (slotEpoch ▸ epochStartOk) lastCallOk participantsOk honest unseen
      (by rw [← slotEpoch] at epochStartOk; exact low)
      duty
    have highLt : dutySlot < first := UInt64.lt_iff_toNat_lt.mpr (by
      have := UInt64.le_iff_toNat_le.mp high
      have := UInt64.le_iff_toNat_le.mp firstPos
      simp only [UInt64.toNat_one] at this
      omega)
    have dutyEpoch : computeEpochAtSlot preset dutySlot = target.epoch := by
      apply UInt64.toNat_inj.mp
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      have lowNat := UInt64.le_iff_toNat_le.mp low
      have highNat := UInt64.lt_iff_toNat_lt.mp highLt
      have firstSum : first.toNat = target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
          preset.SLOTS_PER_EPOCH.toNat := by
        rw [firstNat, nextNat, Nat.add_mul, Nat.one_mul]
      exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    exact signs_of_duty anchorCtx fits votes nonzero
      agree caller originKnown originEpoch descends targetRead epochStartOk beginOk bounded
      callBeginOk atCall (fun t low high => covers t low (by omega)) honest after highLt
      dutyEpoch duty

end EthLib.Consensus.Models.Network

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-! ## The justified test above the root -/

/-- A held block above a root, each of whose descendants passes the justified test of fork choice.

That test is the justified half of the viability of a leaf. -/
private def JustifiedTestAbove (store : Store preset) (fork : Fork) (config : Config)
    (root : Root) : Prop :=
  ∃ (top : Root) (topBlock : ForkedBeaconBlock preset),
    store.blocks[top]? = some topBlock ∧
    store.isAncestor fork ⟨top, .pending⟩ ⟨root, .pending⟩ = .ok true ∧
    ∀ (tip : Root) (source : Checkpoint) (epoch : Epoch),
      store.isAncestor fork ⟨tip, .pending⟩ ⟨top, .pending⟩ = .ok true →
      store.getCurrentStoreEpoch config = .ok epoch →
      store.getVotingSource config tip = .ok source →
      store.justifiedCheckpoint.epoch = GENESIS_EPOCH ∨
        source.epoch = store.justifiedCheckpoint.epoch ∨ epoch.toNat ≤ source.epoch.toNat + 2

/-- A receiver at most one epoch past the root passes the justified test above the root. -/
private theorem early_receiver_source
    -- An anchor store, a time bound and the receiver's time `T`.
    {anchor : Store preset} {time T : ℕ}
    -- The anchor store is the store of the anchor state and block.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The honest stores start from the anchor store.
    (anchored : ∀ w ∈ J, e.start w = anchor)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} {root : Root} {chain : List Root}
    -- In the caller's store, each root of `chain` and `root` has a recent realized justification.
    (realized : AcceptedRealizedRecent ((e.world n).state u) fork (chain ++ [root]))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T) {rootBlock : ForkedBeaconBlock preset} {current : Slot}
    -- The receiver holds the block `rootBlock` at `root`.
    (rootFound : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The receiver's current slot is `current`.
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The receiver's current epoch is at most one after the root's epoch.
    (isEarly : (computeEpochAtSlot preset current).toNat ≤
      (computeEpochAtSlot preset rootBlock.slot).toNat + 1) :
    -- A held block above the root has every descendant pass the justified test of fork choice.
    JustifiedTestAbove ((e.world k).state w) fork config root := by
  have forward := e.forwardReachable
    (fun v hv => (anchored v hv) ▸ Store.ForwardReachable.anchor anchorStore) k w receiver
  have reached := forward.reachable
  have callerBound : (e.world n).time ≤ time := low.trans high
  have receiverBound : (e.world k).time ≤ time := atTime ▸ high
  -- The root's realized justification is at most one epoch older than the root.
  obtain ⟨callerBlock, callerState, callerFound, callerStored, recent⟩ :=
    realized root (by simp)
  have same := agree u caller w receiver n k callerBound receiverBound root callerBlock rootBlock
    callerFound rootFound
  subst same
  obtain ⟨_, atFork⟩ := reached.block_of_fork rootFound
  obtain ⟨state, stored, -⟩ := reached.blockStatesFromParents (atFork ▸ rootFound)
  have stateEq := e.blockStates_eq anchorStore (anchored u caller)
    (anchored w receiver) (agree u caller w receiver n k callerBound receiverBound) callerStored
    stored
  subst stateEq
  refine ⟨root, callerBlock, rootFound, Store.isAncestor_self (node := ⟨root, .pending⟩)
    rootFound, ?_⟩
  intro tip source epoch above epochOk sourceOk
  -- Each voting source above the root is at least the root's realized justification.
  have lower := UInt64.le_iff_toNat_le.mp
    (reached.realized_le_source sound (UInt64.le_of_eq anchorSlot) rootFound stored above
        sourceOk)
  have epochEq : computeEpochAtSlot preset current = epoch := by
    simpa [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
      using epochOk
  subst epochEq
  exact .inr (.inr (by omega))

/-! ## The justified checkpoint of a late receiver -/

/-- A checked call's epoch is at most one after the epoch of a root on the walk from its head. -/
private theorem call_epoch_le_root_add_one
    -- A store, a fast-confirmation store, three roots, two lists of roots, a slot and a block.
    {store : Store preset}
    {fcr : FastConfirmationStore} {head start root : Root} {chain later : List Root}
    {callSlot : Slot} {rootBlock : ForkedBeaconBlock preset}
    -- The block at `root` passes the checkpoint tests of a confirmation from `start`.
    (checked : store.FastConfirmationChecked fork config fcr head start root)
    -- The walk from `head` back to `start` passes `root`.
    (walk : store.getAncestorRoots head start = .ok (chain ++ root :: later))
    -- The store's current slot is `callSlot`.
    (callSlotOk : store.getCurrentSlot config = .ok callSlot)
    -- The store holds the block `rootBlock` at `root`.
    (rootFound : store.blocks[root]? = some rootBlock) :
    -- The epoch of `callSlot` is at most one after the root's epoch.
    (computeEpochAtSlot preset callSlot).toNat ≤
      (computeEpochAtSlot preset rootBlock.slot).toNat + 1 := by
  have callEpochOk : store.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  obtain ⟨cEpoch, -, -, sEpoch, cEpochOk, -, -, sEpochOk, recent, -⟩ := checked
  rw [callEpochOk, Except.ok.injEq] at cEpochOk
  subst cEpoch
  obtain ⟨b, t, bOk, tOk, lt⟩ := Store.slot_lt_of_mem_getAncestorRoots walk (by simp)
    (show root ∈ chain ++ root :: later by simp)
  rw [Store.block_ok_iff.mpr rootFound, Except.ok.injEq] at bOk
  subst bOk
  have sEq : sEpoch = computeEpochAtSlot preset t.slot := by
    simpa [Store.getBlockEpoch, tOk, bind, Except.bind, pure, Except.pure] using sEpochOk.symm
  subst sEq
  have mono := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))
  simp only [computeEpochAtSlot, UInt64.toNat_div] at recent ⊢
  omega

/-- A late receiver's justified checkpoint is not after the root's epoch and at most the call's. -/
private theorem late_justified_not_in_call_epoch {anchor : Store preset} {Δ time : ℕ}
    {T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time` and `horizon`, honest justified and unrealized justified checkpoints agree.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time) {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root)
    {rootBlock : ForkedBeaconBlock preset} {current callSlot : Slot}
    -- The receiver holds the block `rootBlock` at `root`.
    (rootFound : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The receiver's current slot is `current`.
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The caller's current slot is `callSlot`.
    (callSlotOk : ((e.world n).state u).getCurrentSlot config = .ok callSlot)
    -- The receiver's current epoch is more than one after the root's epoch.
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat)
    -- The receiver's justified epoch is after the root's epoch.
    (above : computeEpochAtSlot preset rootBlock.slot <
      ((e.world k).state w).justifiedCheckpoint.epoch)
    -- The receiver's justified epoch is at most the call's epoch.
    (notAfter : ((e.world k).state w).justifiedCheckpoint.epoch ≤
      computeEpochAtSlot preset callSlot) :
    -- Together these hypotheses are contradictory.
    False := by
  -- The receiver's justified checkpoint has an honest signer, who votes in the call's epoch.
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  have forwardOf := e.forwardReachable
    (fun v hv => (anchored v hv) ▸ Store.ForwardReachable.anchor anchorStore)
  have forwardW := forwardOf k w receiver
  have reachedW := forwardW.reachable
  have reachedU := (forwardOf n u caller).reachable
  have callerBound : (e.world n).time ≤ time := low.trans high
  have receiverBound : (e.world k).time ≤ time := atTime ▸ high
  have oneBlock := agree u caller w receiver n k callerBound receiverBound
  have slotEpochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The caller holds the root, the same block.
  have headAbove := inputs.2.1
  obtain ⟨callerBlock, callerFound⟩ := Store.held_of_isAncestor headAbove
  have same := oneBlock root callerBlock rootBlock callerFound rootFound
  subst same
  obtain ⟨callSlot', callBegin, callSlotOk', callBeginOk, atCall⟩ := id atSlot
  have slotEq := Except.ok.inj (callSlotOk'.symm.trans callSlotOk)
  subst slotEq
  have callEpochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot') := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The checked call: its epoch is at most one after the root's, and its tests.
  obtain ⟨cEpoch, cSlot, rEpoch, sEpoch, cEpochOk, cSlotOk, rEpochOk, sEpochOk, recent, tests⟩ :=
    inputs.1
  rw [callEpochOk, Except.ok.injEq] at cEpochOk
  subst cEpoch
  rw [callSlotOk, Except.ok.injEq] at cSlotOk
  subst cSlot
  have rEq : rEpoch = computeEpochAtSlot preset callerBlock.slot := by
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr callerFound, bind, Except.bind, pure,
      Except.pure] using rEpochOk.symm
  subst rEq
  have callRecent := call_epoch_le_root_add_one inputs.1 walk callSlotOk callerFound
  -- So the receiver's justified epoch is the call's.
  have aboveNat := UInt64.lt_iff_toNat_lt.mp above
  have notAfterNat := UInt64.le_iff_toNat_le.mp notAfter
  have cpEpoch : ((e.world k).state w).justifiedCheckpoint.epoch =
      computeEpochAtSlot preset callSlot' := UInt64.toNat_inj.mp (by omega)
  have rootBefore : computeEpochAtSlot preset callerBlock.slot <
      computeEpochAtSlot preset callSlot' := cpEpoch ▸ above
  have anchorEpochEq : anchorEpoch = getCurrentEpoch anchorState := by
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchorStore
    rw [← anchorOk, anchorRun.justifiedCheckpointOk]
  have afterAnchor : anchorEpoch < ((e.world k).state w).justifiedCheckpoint.epoch := by
    have le := UInt64.le_iff_toNat_le.mp
      (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerFound)
    have div := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) le
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [anchorEpochEq, getCurrentEpoch_toNat, ← anchorSlot]
    rw [slotEpochNat] at aboveNat
    omega
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  -- A justified block above the root contradicts the strict descent.
  have close : ((e.world k).state w).isAncestor fork
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true →
      False := fun up =>
    strict (Store.eq_of_isAncestor_antisymm rootFound justifiedFound descends up)
  -- A read of the justified checkpoint on the caller's head above the root contradicts it too.
  have viaCaller (read : ((e.world n).state u).getCheckpointBlock fork head.root
      ((e.world k).state w).justifiedCheckpoint.epoch =
        .ok ((e.world k).state w).justifiedCheckpoint.root) : False := by
    have up := Store.isAncestor_of_getCheckpointBlock_above callerFound headAbove read
      (slot_le_of_epoch_lt positive above)
    exact close (Store.isAncestor_of_same_blocks reachedW oneBlock callerFound
      (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerFound)
      ⟨_, justifiedFound⟩ up)
  -- An honest vote for it from the call's slot on is cast on a head above the root.
  --
  -- That contradicts the strict descent.
  have viaDuty := fun {v} (honest : v ∈ J) {k' data} duty target after before =>
    let window := duty_window_of_slot_le (k' := k') (data := data) anchored fits callBeginOk
      receiver ready currentOk honest duty after before
    (justified_descends_of_duty anchorStore anchored anchorSlot anchorBoundary roots
      caller callerFound callerBound covers high receiver atTime ⟨_, justifiedFound⟩
      (slot_le_of_epoch_lt positive above) honest duty target (atCall.trans_le window.1)
      window.2).resolve_right (e.not_honestCollision_of_agree agree)
  -- The justification's own signer.
  obtain ⟨v, honest, i, -, m, sent, data, member, target, dataBefore⟩ :=
    signed w receiver k current (Nat.zero_le _) receiverBound ready currentOk afterAnchor
  obtain ⟨k', -, duty⟩ := e.exists_maySign_of_signed sent member honest
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset callSlot') = .ok boundary :=
    ⟨_, computeStartSlotAtEpoch_computeEpochAtSlot callSlot'⟩
  have dataEpoch : data.target.epoch = computeEpochAtSlot preset callSlot' := by
    rw [target, cpEpoch]
  -- At the epoch's first slot, the signer votes from the call's slot on.
  by_cases callAtStart : callSlot' ≤ boundary
  · exact close (viaDuty honest duty target
      (UInt64.le_trans callAtStart (boundary_le_of_duty duty (dataEpoch ▸ boundaryOk)))
      dataBefore)
  have offStart : isStartSlotAtEpoch preset callSlot' = .ok false := by
    rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not]
    intro zero
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    simp only [computeEpochAtSlot, UInt64.toNat_div] at boundaryNat
    have slotDiv := Nat.mod_add_div callSlot'.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [Nat.mul_comm] at boundaryNat
    exact callAtStart (UInt64.le_iff_toNat_le.mpr (by omega))
  -- Before the call's slot, the no-conflict test gives an honest third that pins the checkpoint.
  --
  -- It pins it to the call's target.
  --
  -- Or a voter unseen by the call signs it from the call's slot on.
  --
  -- Off the first slot, the no-conflict test passes with an honest count.
  have reservedN := inputs.2.2.1 callSlot' callSlotOk offStart
  have rootNe : computeEpochAtSlot preset callerBlock.slot ≠ computeEpochAtSlot preset callSlot' :=
    UInt64.ne_of_lt rootBefore
  have check : ((e.world n).state u).willNoConflictingCheckpointBeJustified config fork head.root =
      .ok true := by
    rcases tests with old | fresh
    · exact (old.2.2.2 offStart).1
    · exact (fresh.2.2 rootNe).2 offStart
  have cpHorizon : ((e.world k).state w).justifiedCheckpoint.epoch ≤ horizon :=
    UInt64.le_trans
      (forwardW.justified_epoch_le_current sound slots (UInt64.le_of_eq anchorSlot) epochOk).1
      (inHorizon w receiver k _ receiverBound epochOk)
  -- The call's unrealized justification as its target: the receiver has justified it.
  have viaUnrealized : ((e.world n).state u).getCurrentTarget config fork head.root =
      .ok ((e.world n).state u).unrealizedJustifiedCheckpoint → False := by
    intro targetOk
    obtain ⟨epoch', block, epochOk', readTarget, eq⟩ :=
      Store.getCurrentTarget_eq_ok_iff.mp targetOk
    cases Except.ok.inj (epochOk'.symm.trans callEpochOk)
    have sameCheckpoint := selected w receiver u caller k n receiverBound callerBound _ _
      (.inl rfl) (.inr rfl) (by rw [eq, cpEpoch]) cpHorizon
    rw [eq] at sameCheckpoint
    apply viaCaller
    rw [sameCheckpoint]
    exact readTarget
  -- The test reads the call's pulled-up state and target, and the target block's state.
  have nonzeroU := roots u caller n callerBound
  obtain ⟨target0, target0Ok, -⟩ := bind_ok_iff.mp check
  rcases (Store.willNoConflictingCheckpointBeJustified_eq_ok_true_iff target0Ok).mp check with
    same | ⟨⟨state0Fork, state0⟩, -, -, -, state0Ok, -⟩
  · exact viaUnrealized (same ▸ target0Ok)
  -- The caller's epoch is within the horizon, so its pulled-up state crosses no upgrade.
  have pulledFork : ∀ {pulled : ForkedBeaconState preset},
      ((e.world n).state u).getPulledUpHeadState config head.root = .ok pulled →
        pulled.fork = fork := fun pulledOk =>
    (forwardOf n u caller).pulledUpHeadState_fork_of_horizon positive forkWindow
      (fun epoch epochOk => inHorizon u caller n epoch callerBound epochOk) pulledOk
  have sameFork : state0Fork = fork := pulledFork state0Ok
  subst state0Fork
  have read0 : ((e.world n).state u).getCheckpointBlock fork head.root target0.epoch =
      .ok target0.root := by
    obtain ⟨_, _, _, blockRead, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp target0Ok
    exact blockRead
  obtain ⟨-, block0, -, held0, -, -⟩ := Store.isAncestor_of_getCheckpointBlock read0
  obtain ⟨_, atFork⟩ := reachedU.block_of_fork held0
  obtain ⟨anc, ancStored, -⟩ := reachedU.blockStatesFromParents (atFork ▸ held0)
  obtain ⟨fin, finRead, finAnchor, -⟩ :=
    Store.ReachableAt.finalizedState_of_blockState reachedU sound anchorSlot params
        nonzeroU ancStored
  -- The count with its pin reserve gives the pinned quorum.
  rcases quorum_of_no_conflicting_checkpoint (reservedN state0 anc fin target0 state0Ok target0Ok
      ancStored finRead finAnchor)
      check with targetOk |
    ⟨stateFork, state, total, target', slot', first, last, participants, voters, stateOk, totalOk,
      targetOk', slotOk', targetEpochOk, firstOk, lastOk, participantsOk, read, members, large⟩
  · exact viaUnrealized targetOk
  have sameStateFork : stateFork = fork := pulledFork stateOk
  subst stateFork
  have sameState : state = state0 := by
    simpa using Except.ok.inj (stateOk.symm.trans state0Ok)
  have sameTarget := Except.ok.inj (targetOk'.symm.trans target0Ok)
  subst sameState sameTarget
  -- A counted honest third pins the receiver's justification.
  cases Except.ok.inj (slotOk'.symm.trans callSlotOk)
  have targetEpoch := Except.ok.inj (targetEpochOk.symm.trans callEpochOk)
  obtain ⟨v, voter, i, -, m, sent, data, member, dataTarget, dataBefore⟩ :=
    (pinned u caller n head.root state total _ voters callerBound ⟨head, headOk, rfl⟩
      stateOk totalOk callEpochOk target' anc fin targetOk' ancStored finRead finAnchor
      (fun v hv => ⟨(members v hv).1, (members v hv).2.1⟩) large w
      receiver k current (Nat.zero_le _) receiverBound ready currentOk cpEpoch
      (cpEpoch ▸ afterAnchor)).resolve_right (e.not_honestCollision_of_agree agree)
  obtain ⟨honest, -, signsOrUnseen⟩ := members v voter
  rcases signsOrUnseen with ⟨j, -, other, otherSent, otherData, otherSigned, otherTarget⟩ | unseen
  · -- The voter signed the call's target: one honest target per epoch.
    have sameData := e.data_eq_of_signed_of_target_epoch slots sent otherSent member otherSigned
      honest (by rw [dataTarget, otherTarget, cpEpoch, targetEpoch])
    apply viaCaller
    rw [← dataTarget, sameData, otherTarget]
    exact read
  · -- A voter unseen by the call votes from the call's slot on.
    obtain ⟨k'', -, duty'⟩ := e.exists_maySign_of_signed sent member honest
    have dutyCopy := duty'
    obtain ⟨index, assigned, -⟩ := dutyCopy
    have epochSlot : data.target.epoch = computeEpochAtSlot preset callSlot' := by
      rw [dataTarget, cpEpoch]
    have lowSlot := boundary_le_of_duty duty' (by rw [epochSlot]; exact firstOk)
    have after := duty_after_call anchorStore anchored positive (by omega) windows caller
      callerBound headOk callSlotOk firstOk lastOk participantsOk honest unseen lowSlot assigned
    exact close (viaDuty honest duty' dataTarget after dataBefore)

/-- A late receiver's justified checkpoint is at or before the root's epoch. -/
private theorem late_justified_le_root {anchor : Store preset} {Δ time T : ℕ}
    {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time` and `horizon`, honest justified and unrealized justified checkpoints agree.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time) {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root)
    {rootBlock : ForkedBeaconBlock preset} {current : Slot}
    -- The receiver holds the block `rootBlock` at `root`.
    (rootFound : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The receiver's current slot is `current`.
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The receiver's current epoch is more than one after the root's epoch.
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat) :
    -- The receiver's justified epoch is at most the root's epoch.
    ((e.world k).state w).justifiedCheckpoint.epoch ≤ computeEpochAtSlot preset rootBlock.slot := by
  -- A checkpoint after the call's epoch has an honest signer with a duty after the call.
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  by_contra notBelow
  have above := UInt64.not_le.mp notBelow
  have callerBound : (e.world n).time ≤ time := low.trans high
  have receiverBound : (e.world k).time ≤ time := atTime ▸ high
  obtain ⟨callSlot, callBegin, callSlotOk, callBeginOk, atCall⟩ := id atSlot
  by_cases afterCall : computeEpochAtSlot preset callSlot <
      ((e.world k).state w).justifiedCheckpoint.epoch
  swap
  · exact late_justified_not_in_call_epoch slots positive fits windows params ring
      anchorCtx sound anchorOk inHorizon forkWindow roots agree selected
      pinned signed caller atSlot headOk inputs walk low high covers receiver atTime ready tree
      descends strict
      rootFound currentOk callSlotOk isLate above
      (UInt64.not_lt.mp afterCall)
  -- The caller holds the root, the same block.
  obtain ⟨callerBlock, callerFound⟩ := Store.held_of_isAncestor inputs.2.1
  have same := agree u caller w receiver n k callerBound receiverBound root callerBlock
    rootBlock callerFound rootFound
  subst same
  -- The signer of the receiver's justified checkpoint.
  have callEpochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  have anchorBefore := (inputs.2.2.2.2.2 _ callEpochOk).2
  have anchorEpochEq : anchorEpoch = getCurrentEpoch anchorState := by
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchorStore
    rw [← anchorOk, anchorRun.justifiedCheckpointOk]
  obtain ⟨v, honest, i, -, m, sent, data, member, target, before⟩ := signed w receiver k current
    (Nat.zero_le _) receiverBound ready currentOk
    (by rw [anchorEpochEq]; exact UInt64.lt_trans anchorBefore afterCall)
  obtain ⟨k', -, duty⟩ := e.exists_maySign_of_signed sent member honest
  -- Its duty is in the justified epoch, after the call's, so after the call's slot.
  have after : callSlot ≤ data.slot := by
    obtain ⟨_, -, -, -, -, ⟨_, _, _, _, _, _, _, _, dataOk⟩, -⟩ := id duty
    have epochLt := UInt64.lt_iff_toNat_lt.mp (target ▸ afterCall)
    rw [target_epoch_eq_of_getAttestationData dataOk] at epochLt
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochLt
    exact UInt64.le_of_lt (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_div_lt_div epochLt))
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨low', high'⟩ := duty_window_of_slot_le anchored fits callBeginOk receiver ready currentOk
    honest duty after before
  -- That duty puts the checkpoint above the root, against the strict descent.
  have up := (justified_descends_of_duty anchorStore anchored anchorSlot anchorBoundary
    roots caller callerFound callerBound covers high receiver atTime
    ⟨justifiedBlock, justifiedFound⟩ (slot_le_of_epoch_lt positive above) honest duty target
    (atCall.trans_le low') high').resolve_right (e.not_honestCollision_of_agree agree)
  exact strict (Store.eq_of_isAncestor_antisymm rootFound justifiedFound descends up)

/-! ## A late receiver of a root before the call's epoch -/

/-- A late receiver of a root before the call's epoch passes the justified test above the head. -/
private theorem late_previous_receiver_source {anchor : Store preset} {Δ time : ℕ}
    {T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Up to `time`, delayed blocks pass the remaining checks of the honest block handlers.
    (admitted : BlocksAdmitted e 0 Δ time)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores do not hold the parent of the anchor block.
    (anchorParent : AnchorParentAbsent (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time` and `horizon`, honest justified and unrealized justified checkpoints agree.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- The anchor state's genesis time, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- Up to `time`, a held justification past the anchor reads each honest finality at or below it.
    (heldReads : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time →
      (e.world j).time ≤ time → ∀ (r : Root) (st : BeaconState preset fork),
      ((e.world j).state b).blockStates[r]? = some ⟨fork, st⟩ →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock fork st.currentJustifiedCheckpoint.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
      .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- In the caller's store, each root of `chain` and `root` has a recent realized justification.
    (realized : AcceptedRealizedRecent ((e.world n).state u) fork (chain ++ [root]))
    -- Each such earlier-epoch root is below the head, whose state's justified epoch reaches it.
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) fork config head.root
      (chain ++ [root]))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root)
    {rootBlock : ForkedBeaconBlock preset} {current callSlot : Slot}
    -- The receiver holds the block `rootBlock` at `root`.
    (rootFound : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The receiver's current slot is `current`.
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The caller's current slot is `callSlot`.
    (callSlotOk : ((e.world n).state u).getCurrentSlot config = .ok callSlot)
    -- The root's epoch is before the call's epoch.
    (previous : computeEpochAtSlot preset rootBlock.slot < computeEpochAtSlot preset callSlot)
    -- The receiver's current epoch is more than one after the root's epoch.
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat) :
    -- A held block above the root has every descendant pass the justified test of fork choice.
    JustifiedTestAbove ((e.world k).state w) fork config root := by
  -- The call's head realizes the root's epoch, and the receiver holds the head.
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  have justifiedLe := late_justified_le_root slots positive fits windows params ring
      anchorCtx sound anchorOk inHorizon forkWindow roots agree selected
      pinned signed caller atSlot headOk inputs walk low high covers receiver atTime ready tree
      descends strict
      rootFound currentOk isLate
  -- The anchor store runs on the model's time of genesis.
  have anchorClock : anchor.genesisTimeMs = genesisTimeMs :=
    (getForkchoiceStore_timeMs anchorStore).1.trans anchorGenesis
  have forwardOf := e.forwardReachable
    (fun v hv => (anchored v hv) ▸ Store.ForwardReachable.anchor anchorStore)
  have forwardW := forwardOf k w receiver
  have reachedW := forwardW.reachable
  have reachedU := (forwardOf n u caller).reachable
  have callerBound : (e.world n).time ≤ time := low.trans high
  have receiverBound : (e.world k).time ≤ time := atTime ▸ high
  have oneBlock := agree u caller w receiver n k callerBound receiverBound
  have slotEpochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The caller holds the root, the same block.
  have rootMem : root ∈ chain ++ [root] := by simp
  obtain ⟨callerBlock, callerState, callerFound, callerStored, rootRecent⟩ := realized root rootMem
  have same := oneBlock root callerBlock rootBlock callerFound rootFound
  subst same
  have callEpochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The call's epoch is the one after the root's: the walk starts at most one epoch back.
  have callRecent := call_epoch_le_root_add_one inputs.1 walk callSlotOk callerFound
  -- The caller's head realized the root's epoch.
  obtain ⟨headState, headStored, headAbove, headRealized⟩ :=
    realizedHead root rootMem _ callerBlock callEpochOk callerFound previous
  obtain ⟨headBlock, headKnown, -⟩ := Store.slot_le_of_isAncestor callerFound headAbove
  -- The receiver's slot starts more than one delay after the call.
  have genesisOf := e.genesisTimeMs_eq_of_honest anchored (i := 0) receiver
    (by simpa [Execution.world_zero, World.initial, anchored w receiver] using anchorClock)
    receiver
  obtain ⟨currentBegin, currentBeginOk, currentBeginLe⟩ :=
    slotStart_le_clock (genesisOf k) currentOk (UInt64.le_refl _)
  rw [ready.1] at currentBeginLe
  obtain ⟨callSlot', callBegin, callSlotOk', callBeginOk, atCall⟩ := atSlot
  have slotEq := Except.ok.inj (callSlotOk'.symm.trans callSlotOk)
  subst slotEq
  have callBefore : callSlot' < current := by
    apply UInt64.lt_iff_toNat_lt.mpr
    by_contra notLt
    have mono := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) (Nat.le_of_not_lt notLt)
    rw [slotEpochNat, slotEpochNat] at isLate
    rw [slotEpochNat, slotEpochNat] at callRecent
    omega
  have delay := fits.start_add_lt_of_lt slots callBefore callBeginOk currentBeginOk
  -- The receiver's finality is held, as the anchor state's root is not zero.
  obtain ⟨anchorKey, -, anchorFound⟩ := reachedW.anchor_known
  have nonzero := roots w receiver k receiverBound anchorKey ⟨fork, anchorBlock⟩ anchorFound
  have finalizedKnown := reachedW.finalized_known sound (UInt64.le_of_eq anchorSlot) positive
    window nonzero
  -- The caller's head reads the receiver's finality.
  have finalRead : ((e.world n).state u).getCheckpointBlock fork head.root
      ((e.world k).state w).finalizedCheckpoint.epoch =
        .ok ((e.world k).state w).finalizedCheckpoint.root := by
    by_cases atAnchor : ((e.world k).state w).finalizedCheckpoint.epoch ≤
        getCurrentEpoch anchorState
    · obtain ⟨epochEq, rootHash⟩ := reachedW.finalized_eq_anchor_of_epoch_le atAnchor
      obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchorStore
      rw [epochEq, ← anchorRun.anchorRoot_eq rootHash]
      exact reachedU.getCheckpointBlock_anchor anchorSlot anchorBoundary
        (anchorParent u caller n callerBound) headKnown anchorRun.anchorRootOk
    have finalBelow := (reachedW.finalized_lt_justified_or_anchor sound).resolve_left atAnchor
    -- The root's realized justification is a selected checkpoint at or after the finality.
    obtain ⟨_, atFork⟩ := reachedW.block_of_fork rootFound
    obtain ⟨rootState, rootStored, -⟩ := reachedW.blockStatesFromParents (atFork ▸ rootFound)
    have stateEq := e.blockStates_eq anchorStore (anchored u caller)
      (anchored w receiver) oneBlock callerStored rootStored
    subst stateEq
    have finalNat := UInt64.lt_iff_toNat_lt.mp finalBelow
    have justifiedNat := UInt64.le_iff_toNat_le.mp justifiedLe
    have finalLe : ((e.world k).state w).finalizedCheckpoint.epoch ≤
        callerState.currentJustifiedCheckpoint.epoch :=
      UInt64.le_iff_toNat_le.mpr (by omega)
    have later : getCurrentEpoch anchorState < callerState.currentJustifiedCheckpoint.epoch :=
      UInt64.lt_of_lt_of_le (UInt64.not_le.mp atAnchor) finalLe
    have sliceRead := heldReads w receiver w receiver k k receiverBound receiverBound root
      callerState rootStored later finalLe
    have rootRead : ((e.world k).state w).getCheckpointBlock fork root
        callerState.currentJustifiedCheckpoint.epoch =
          .ok callerState.currentJustifiedCheckpoint.root := by
      rcases reachedW.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot) positive
          window rootStored (.inl (by simp)) later with ⟨ok, -⟩ | zero
      · exact ok
      · rw [reachedW.anchorState_root, Except.ok.injEq] at zero
        exact absurd zero nonzero
    have composed := (Store.getCheckpointBlock_trans rootRead finalLe).trans sliceRead
    -- The read moves to the caller's store, and up to its head.
    have boundaryRead := composed
    unfold Store.getCheckpointBlock at boundaryRead
    obtain ⟨boundary, boundaryOk, -⟩ := bind_ok_iff.mp boundaryRead
    have boundaryOk := mapError_ok_iff.mp boundaryOk
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    have anchorNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp atAnchor)
    rw [getCurrentEpoch_toNat] at anchorNat
    have aboveAnchor : anchorBlock.slot ≤ boundary := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [anchorSlot, boundaryNat]
      have split := Nat.lt_div_mul_add (a := anchorState.slot.toNat) positive
      have mono := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt anchorNat)
      rw [Nat.succ_mul] at mono
      omega
    have moved := Store.getCheckpointBlock_of_same_blocks reachedU
      (agree w receiver u caller k n receiverBound callerBound) boundaryOk aboveAnchor
      ⟨_, callerFound⟩ composed
    have below : boundary ≤ callerBlock.slot := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [boundaryNat]
      rw [slotEpochNat] at justifiedNat
      have mono := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
        (show ((e.world k).state w).finalizedCheckpoint.epoch.toNat ≤
          callerBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat by omega)
      have back := Nat.div_mul_le_self callerBlock.slot.toNat preset.SLOTS_PER_EPOCH.toNat
      omega
    exact Store.getCheckpointBlock_of_isAncestor (node := ⟨head.root, .pending⟩)
      callerFound headAbove boundaryOk below moved
  -- The receiver holds the head: the head was held more than one delay before.
  have late : max (e.world n).time 0 + Δ ≤ (e.world k).time := by
    rw [Nat.max_zero, atCall]
    omega
  obtain ⟨headHeld, -⟩ := (e.blocks_of_partiallySynchronous sync admitted anchorStore caller
    receiver (anchored u caller) (anchored w receiver) late receiverBound ready finalizedKnown
    headKnown finalRead).resolve_right (e.not_honestCollision_of_agree agree)
  have headAboveW := Store.isAncestor_of_same_blocks reachedW oneBlock callerFound
    (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerFound) ⟨_, headHeld⟩ headAbove
  obtain ⟨_, atFork⟩ := reachedW.block_of_fork headHeld
  obtain ⟨receiverHeadState, receiverHeadStored, -⟩ :=
    reachedW.blockStatesFromParents (atFork ▸ headHeld)
  have stateEq := e.blockStates_eq anchorStore (anchored u caller)
    (anchored w receiver) oneBlock headStored receiverHeadStored
  subst stateEq
  -- Every tip above the head reads the receiver's justified epoch as its source.
  refine ⟨head.root, headBlock, headHeld, headAboveW, ?_⟩
  intro tip source epoch above _ sourceOk
  -- Each voting source above the head is then at least the receiver's justified epoch.
  have lower := reachedW.realized_le_source sound (UInt64.le_of_eq anchorSlot) headHeld
      receiverHeadStored above
    sourceOk
  have anchorLower : getCurrentEpoch anchorState ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := by
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchorStore
    have lower := (e.checkpointsAdvance_of_le w (Nat.zero_le k)).1.epoch_le
    simp only [Execution.world_zero, World.initial, anchored w receiver,
      anchorRun.justifiedCheckpointOk] at lower
    exact lower
  have upper := forwardW.votingSource_le_justified sound positive slots anchorLower sourceOk
  have sameEpoch : source.epoch = ((e.world k).state w).justifiedCheckpoint.epoch :=
    UInt64.le_antisymm upper (UInt64.le_trans justifiedLe (UInt64.le_trans headRealized lower))
  exact .inr (.inl sameEpoch)

/-! ## A late receiver of a root of the call's epoch -/

/-- A late receiver of a root of the call's epoch passes the justified test above a seed. -/
private theorem late_current_receiver_source {anchor : Store preset} {Δ time T : ℕ}
    {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- From Gloas, up to `time`, honest held and justified states have registries within the limit.
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit (e := e) time)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e time)
    -- Honest duties due by `time` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) time)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time` and `horizon`, honest justified and unrealized justified checkpoints agree.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- Up to `time`, a call's honest voter set keeps its stake in counting states, up to a reserve.
    (drift : QuorumDriftWithin (e := e) horizon time)
    -- Up to `time`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    -- The anchor state's genesis time, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- Up to `time`, a target with an honest quorum at a call is included by the epoch after next.
    (included : TargetIncluded (e := e) time)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- After `n` events, the caller's store is up to date.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- By `time`, at the start of the epoch after the target, up-to-date caller stores read a head.
    (rollover : CallRolloverRead (e := e) u n head.root time)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from `start` from the call through `time`.
    (startCovers : HonestHeadsCover (e := e) start (e.world n).time (time + 1))
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root)
    {rootBlock : ForkedBeaconBlock preset} {current callSlot : Slot}
    -- The receiver holds the block `rootBlock` at `root`.
    (rootFound : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The receiver's current slot is `current`.
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The caller's current slot is `callSlot`.
    (callSlotOk : ((e.world n).state u).getCurrentSlot config = .ok callSlot)
    -- The root is in the call's epoch.
    (sameEpoch : computeEpochAtSlot preset rootBlock.slot = computeEpochAtSlot preset callSlot)
    -- The receiver's current epoch is more than one after the root's epoch.
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat) :
    -- A held block above the root has every descendant pass the justified test of fork choice.
    JustifiedTestAbove ((e.world k).state w) fork config root := by
  -- The seed is a held block above the root that includes the honest votes for the call's target.
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  have justifiedLe := late_justified_le_root slots positive fits windows params ring
      anchorCtx sound anchorOk inHorizon forkWindow roots agree selected
      pinned signed caller atSlot headOk inputs walk low high covers receiver atTime ready tree
      descends strict
    rootFound currentOk isLate
  have forwardOf : ∀ v ∈ J, ∀ i, Store.ForwardReachable config anchorState anchorBlock
      ((e.world i).state v) := fun v hv i =>
    e.forwardReachable (fun a ha => (anchored a ha) ▸ Store.ForwardReachable.anchor anchorStore)
      i v hv
  have callerBound : (e.world n).time ≤ time := low.trans high
  have receiverBound : (e.world k).time ≤ time := atTime ▸ high
  have reachedN := (forwardOf u caller n).reachable
  have forwardK := forwardOf w receiver k
  have reachedK := forwardK.reachable
  have heldOf {s : Store preset} {a b : Root}
      (h : s.isAncestor fork ⟨a, .pending⟩ ⟨b, .pending⟩ = .ok true) :
      ∃ block, s.blocks[b]? = some block :=
    Store.held_of_isAncestor h
  -- The caller holds the root, the same block as the receiver.
  obtain ⟨callerBlock, rootFoundN⟩ := heldOf inputs.2.1
  have sameRoot := agree u caller w receiver n k callerBound receiverBound root callerBlock
    rootBlock rootFoundN rootFound
  rw [sameRoot] at rootFoundN
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  have rootEpochOkN : ((e.world n).state u).getBlockEpoch root =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getBlockEpoch, Store.block_ok_iff.mpr rootFoundN, sameEpoch, bind, Except.bind,
      pure, Except.pure]
  have callEpochs := inputs.2.2.2.2.2 _ epochOk
  have slotEpochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  have lateNat : (computeEpochAtSlot preset callSlot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat := by
    rw [← sameEpoch]
    exact isLate
  -- At an epoch's first slot, the root is of an earlier epoch.
  by_cases atBoundary : isStartSlotAtEpoch preset callSlot = .ok false
  swap
  · exfalso
    have startTrue : isStartSlotAtEpoch preset callSlot = .ok true := by
      rw [isStartSlotAtEpoch_eq] at atBoundary ⊢
      simpa using atBoundary
    exact inputs.2.2.2.2.1 callSlot _ _ callSlotOk startTrue epochOk rootEpochOkN rfl
  -- The call's slot and the next epoch's boundary start before the receiver's time.
  obtain ⟨callSlot', callBegin, callSlotOk', callBeginOk, atCall⟩ := id atSlot
  cases Except.ok.inj (callSlotOk'.symm.trans callSlotOk)
  have genesisK := e.genesisTimeMs_eq_of_honest anchored (i := 0) receiver
    (by simpa [Execution.world_zero, World.initial, anchored w receiver] using
      (getForkchoiceStore_timeMs anchorStore).1.trans anchorGenesis) receiver k
  obtain ⟨currentBegin, currentBeginOk, currentBeginLe⟩ :=
    slotStart_le_clock genesisK currentOk (UInt64.le_refl _)
  rw [ready.1, atTime] at currentBeginLe
  have callLt : callSlot < current := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_div_lt_div
    (c := preset.SLOTS_PER_EPOCH.toNat) (by rw [← slotEpochNat, ← slotEpochNat]; omega))
  have callBefore := fits.start_add_lt_of_lt slots callLt callBeginOk currentBeginOk
  have callBeforeT : (e.world n).time < T := by omega
  obtain ⟨next, boundary, nextOk, boundaryOk, boundaryLt⟩ := exists_nextEpochStart_lt positive
      lateNat
  obtain ⟨begin, beginOk, -, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt boundaryLt) currentBeginOk
  have beginBefore := fits.start_add_lt_of_lt slots boundaryLt beginOk currentBeginOk
  have beginLe : begin.toNat ≤ time := by omega
  -- The record of the target check of the call's epoch.
  obtain ⟨readEpoch, readSlot, rootEpoch, startEpoch, readEpochOk, -, readRootOk, startEpochOk, -,
    branches⟩ := inputs.1
  cases Except.ok.inj (readEpochOk.symm.trans epochOk)
  cases Except.ok.inj (readRootOk.symm.trans rootEpochOkN)
  have record : ∃ q, q ≤ n ∧ ∃ (origin : Root) (headQ : ForkChoiceNode),
      UpToDate config checks sources (e.world q).time ((e.world q).view u) ((e.world q).state u) ∧
      (∃ slot begin, ((e.world q).state u).getCurrentSlot config = .ok slot ∧
        computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
        (e.world q).time = begin.toNat) ∧
      ((e.world q).state u).getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset callSlot) ∧
      ((e.world q).state u).getHead config fork = .ok headQ ∧
      ((e.world q).state u).willCurrentTargetBeJustified config fork headQ.root = .ok true ∧
      ((e.world q).state u).isAncestor fork ⟨headQ.root, .pending⟩ ⟨origin, .pending⟩ = .ok true ∧
      ReservedTargetVotes (e := e) margin u q headQ.root ∧
      ((e.world n).state u).getBlockEpoch origin = .ok (computeEpochAtSlot preset callSlot) ∧
      ((e.world n).state u).isAncestor fork ⟨root, .pending⟩ ⟨origin, .pending⟩ = .ok true ∧
      HonestHeadsCover (e := e) origin (e.world q).time ((e.world n).time + 1) := by
    rcases branches with old | currentBranch
    · exact absurd rfl old.2.1
    by_cases sameStart : startEpoch = computeEpochAtSlot preset callSlot
    swap
    -- The call itself checked the target.
    · exact ⟨n, le_rfl, root, head, upToDate, atSlot, epochOk, headOk,
        currentBranch.2.1 rfl sameStart, inputs.2.1, inputs.2.2.1 callSlot callSlotOk atBoundary,
        rootEpochOkN, Store.isAncestor_self (node := ⟨root, .pending⟩) rootFoundN,
        fun t lo hi => covers t lo (by omega)⟩
    -- The start's record serves for the root above it.
    subst sameStart
    obtain ⟨q, qLe, origin, -, originEpoch, startAbove, arm, originCover⟩ :=
      inputs.2.2.2.1 _ epochOk startEpochOk
    rcases arm with anchorOrigin | ⟨headQ, readyQ, epochQ, headQOk, checkQ, originBelow, countQ,
      atSlotQ⟩
    · exfalso
      obtain ⟨anchorKey, anchorHash, anchorKnown⟩ := reachedN.anchor_known
      obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchorStore
      simp only [anchorRun.finalizedCheckpointOk, anchorRun.anchorRoot_eq anchorHash]
        at anchorOrigin
      subst anchorOrigin
      simp only [Store.getBlockEpoch, Store.block_ok_iff.mpr anchorKnown, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at originEpoch
      have after := callEpochs.2
      rw [← originEpoch, ForkedBeaconBlock.slot_mk, anchorSlot] at after
      exact absurd after (UInt64.lt_irrefl _)
    obtain ⟨originBlock, originFoundN⟩ := heldOf startAbove
    have startHead := startCovers (e.world n).time le_rfl (by omega) u caller n head rfl upToDate
      headOk
    rw [Store.isAncestor_getHead_root headOk] at startHead
    obtain ⟨startBlock, startFound⟩ := heldOf startHead
    obtain ⟨rootRead, startRead, rootReadOk, startReadOk, slotLt⟩ :=
      Store.slot_lt_of_mem_getAncestorRoots (member := root) walk (by simp) (by simp)
    rw [Store.block_ok_iff, rootFoundN, Option.some.injEq] at rootReadOk
    rw [Store.block_ok_iff, startFound, Option.some.injEq] at startReadOk
    rw [← rootReadOk, ← startReadOk] at slotLt
    -- Both are ancestors of the head, and the start is the earlier.
    have rootAboveStart := (Store.comparable_of_ancestors rootFoundN startFound inputs.2.1
      startHead).resolve_right fun startAbove => by
        obtain ⟨rootBlock', rootFound', le⟩ := Store.slot_le_of_isAncestor rootFoundN startAbove
        rw [startFound, Option.some.injEq] at rootFound'
        subst rootBlock'
        exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le slotLt le)
    exact ⟨q, qLe, origin, headQ, readyQ, atSlotQ, epochQ, headQOk, checkQ, originBelow, countQ,
      originEpoch, Store.isAncestor_trans startFound originFoundN rootAboveStart
        startAbove, originCover⟩
  obtain ⟨q, qLe, origin, headQ, readyQ, atSlotQ, epochQ, headQOk, checkQ, originBelow, countQ,
    originEpochN, rootAboveOrigin, originCover⟩ := record
  have qBound : (e.world q).time ≤ time := (e.monotone_time qLe).trans callerBound
  have forwardQ := forwardOf u caller q
  have reachedQ := forwardQ.reachable
  have sameQN := agree u caller u caller q n qBound callerBound
  have sameQK := agree u caller w receiver q k qBound receiverBound
  have sameNK := agree u caller w receiver n k callerBound receiverBound
  -- The reads of the record's call: its pulled-up state, its target and the target's state.
  obtain ⟨⟨pulledFork, pulled⟩, -, support, -, -, pulledOk, -, supportOk, -, -, -⟩ :=
    Store.willCurrentTargetBeJustified_eq_ok_true_iff.mp checkQ
  -- The record's call is within the horizon, so its pulled-up state crosses no upgrade.
  have sameFork : pulledFork = fork :=
    (forwardOf u caller q).pulledUpHeadState_fork_of_horizon positive forkWindow
      (fun epoch epochOk => inHorizon u caller q epoch qBound epochOk) pulledOk
  subst pulledFork
  obtain ⟨target, targetOk⟩ : ∃ target,
      ((e.world q).state u).getCurrentTarget config fork headQ.root = .ok target := by
    have score := supportOk
    unfold Store.computeHonestFfgSupportForCurrentTarget at score
    simp only [bind_ok_iff, mapError_ok_iff] at score
    obtain ⟨_, _, _, _, _, _, scoreValue, scoreOk, _⟩ := score
    unfold Store.getCurrentTargetScore at scoreOk
    obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp scoreOk
    exact ⟨target, targetOk⟩
  obtain ⟨tEpoch, tRoot, tEpochOk, tRead, targetEq⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have targetEpoch : target.epoch = computeEpochAtSlot preset callSlot := by
    rw [targetEq]
    exact Except.ok.inj (tEpochOk.symm.trans epochQ)
  have targetRead : ((e.world q).state u).getCheckpointBlock fork headQ.root target.epoch =
      .ok target.root := by
    rw [targetEq]
    exact tRead
  have targetNat := congrArg UInt64.toNat targetEpoch
  obtain ⟨-, targetBlock, -, targetHeld, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  obtain ⟨_, atFork⟩ := reachedQ.block_of_fork targetHeld
  obtain ⟨anc, ancStored, -⟩ := reachedQ.blockStatesFromParents (atFork ▸ targetHeld)
  obtain ⟨fin, finRead, finAnchor, -⟩ :=
    Store.ReachableAt.finalizedState_of_blockState reachedQ sound anchorSlot params
      (roots u caller q qBound) ancStored
  have count := countQ pulled anc fin target pulledOk targetOk ancStored finRead finAnchor
  -- The origin is the same block at the record's call, at the call and at the receiver.
  obtain ⟨originBlock, originHeldQ⟩ := heldOf originBelow
  have originHeldN := e.blocks_of_le qLe originHeldQ
  have originEpochNat : computeEpochAtSlot preset originBlock.slot = target.epoch := by
    rw [targetEpoch]
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr originHeldN, bind, Except.bind, pure,
      Except.pure] using originEpochN
  have originEpochQ : ((e.world q).state u).getBlockEpoch origin = .ok target.epoch := by
    simp [Store.getBlockEpoch, Store.block_ok_iff.mpr originHeldQ, originEpochNat, bind,
      Except.bind, pure, Except.pure]
  have rootAboveOriginK := Store.isAncestor_of_same_blocks reachedK sameNK originHeldN
    (reachedN.anchorSlot_le (UInt64.le_of_eq anchorSlot) originHeldN) ⟨_, rootFound⟩
    rootAboveOrigin
  obtain ⟨originBlockK, originHeldK⟩ := heldOf rootAboveOriginK
  have sameOrigin := sameQK origin originBlock originBlockK originHeldQ originHeldK
  rw [← sameOrigin] at originHeldK
  -- The origin stays covered from the record's call through the next boundary.
  have coverage : HonestHeadsCover (e := e) origin (e.world q).time (begin.toNat + 1) := by
    intro earlier lo hi a member i hd atI readyI hdOk
    by_cases early : earlier < (e.world n).time + 1
    · exact originCover earlier lo early a member i hd atI readyI hdOk
    have iBound : (e.world i).time ≤ time := by omega
    have aboveRoot := covers earlier (by omega) (by omega) a member i hd atI readyI hdOk
    rw [Store.isAncestor_getHead_root hdOk] at aboveRoot ⊢
    obtain ⟨rootBlockI, rootHeldI⟩ := heldOf aboveRoot
    have copied := Store.isAncestor_of_same_blocks (forwardOf a member i).reachable
      (agree u caller a member n i callerBound iBound) originHeldN
      (reachedN.anchorSlot_le (UInt64.le_of_eq anchorSlot) originHeldN) ⟨_, rootHeldI⟩
      rootAboveOrigin
    obtain ⟨originBlockI, originHeldI⟩ := heldOf copied
    exact Store.isAncestor_trans rootHeldI originHeldI aboveRoot copied
  -- The caller reads the same target, so the rollover read applies to it.
  have headAboveOrigin := Store.isAncestor_trans rootFoundN originHeldN
    inputs.2.1 rootAboveOrigin
  have targetN : ((e.world n).state u).getCurrentTarget config fork head.root = .ok target :=
    Store.getCurrentTarget_eq_ok_iff.mpr ⟨target.epoch, target.root, targetEpoch ▸ epochOk,
      Store.getCheckpointBlock_of_shared_origin reachedQ reachedN anchorSlot sameQN
          targetRead originHeldQ
        originBelow originEpochNat headAboveOrigin, rfl⟩
  have nextOk' : addChecked target.epoch 1 = .ok next := targetEpoch ▸ nextOk
  have windowRead := rollover target next boundary begin targetN nextOk' boundaryOk beginOk beginLe
  -- The current-target step at the record's call names the honest voters of the target.
  obtain ⟨pulled', total, voters, pulledOk', totalOk, twoThirds, members⟩ :=
    (Execution.honestTargetVotes_signed_of_checked slots (by omega)
      (fun gloas w hw k hk => (registries gloas w hw k hk).1) fits prompt
      votes windows fit roots anchorCtx caller readyQ
      atSlotQ headQOk checkQ count targetOk
      (fun next scheduled => Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp
        (inHorizon u caller q target.epoch qBound (by rw [targetEq]; exact tEpochOk)))
        (forkWindow next scheduled))
      originEpochQ originBelow nextOk' boundaryOk beginOk
      beginLe coverage windowRead).resolve_right (e.not_honestCollision_of_agree agree)
  cases Except.ok.inj (pulledOk'.symm.trans pulledOk)
  -- Assumption 3: a seed above the root carries the voters' target votes.
  have receiverEpochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have rootEpochK : ((e.world k).state w).getBlockEpoch root = .ok target.epoch := by
    simp [Store.getBlockEpoch, Store.block_ok_iff.mpr rootFound, sameEpoch, targetEpoch, bind,
      Except.bind, pure, Except.pure]
  have rootReadK := Store.getCheckpointBlock_of_shared_origin reachedQ reachedK anchorSlot sameQK
      targetRead
    originHeldQ originBelow originEpochNat rootAboveOriginK
  obtain ⟨seed, seedBlock, seedState, seedHeld, seedStored, seedAbove, seedLower, seedUpper,
      seedRead, seedVotes⟩ :=
    (included u caller q n qLe callerBound headQ pulled total target voters headQOk pulledOk
      targetOk totalOk (targetEpoch ▸ epochQ) (targetEpoch ▸ epochOk) (by omega) next boundary
      begin nextOk' boundaryOk beginOk (fun v hv => ⟨(members v hv).1, (members v hv).2.2⟩)
      w receiver k (computeEpochAtSlot preset current) receiverBound (by omega) ready
      receiverEpochOk (by omega) root target.epoch rootEpochK (UInt64.le_refl _) rootReadK
      (by rw [atTime]; exact covers)).resolve_right (e.not_honestCollision_of_agree agree)
  have seedSlot := reachedK.blockState_slot_eq anchorSlot seedHeld seedStored
  have seedEpochEq : getCurrentEpoch seedState = computeEpochAtSlot preset seedBlock.slot := by
    simp only [getCurrentEpoch, seedSlot]
  have seedLowerNat := UInt64.le_iff_toNat_le.mp seedLower
  have seedLate : computeEpochAtSlot preset seedBlock.slot < computeEpochAtSlot preset current :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  have receiverHorizon := inHorizon w receiver k _ receiverBound receiverEpochOk
  have aboveOriginOf {P : Root}
      (above : ((e.world k).state w).isAncestor fork ⟨P, .pending⟩ ⟨seed, .pending⟩ = .ok true) :
      ((e.world k).state w).isAncestor fork ⟨P, .pending⟩ ⟨origin, .pending⟩ = .ok true :=
    Store.isAncestor_trans seedHeld originHeldK above
      (Store.isAncestor_trans rootFound originHeldK seedAbove rootAboveOriginK)
  -- The voters are active at the target epoch in each state above the seed.
  have active : ∀ (P : Root) (Ps : BeaconState preset fork),
      ((e.world k).state w).blockStates[P]? = some ⟨fork, Ps⟩ →
      ((e.world k).state w).isAncestor fork ⟨P, .pending⟩ ⟨seed, .pending⟩ = .ok true →
      ∀ v ∈ voters, v ∈ getActiveValidatorIndices Ps target.epoch := by
    intro P Ps stored above v member
    have eq := active_eq_of_common_origin anchorStore anchored anchorSlot caller
      receiver sameQK originHeldQ originHeldK pulledOk (Store.blockState_ok_iff.mpr stored)
      originBelow (aboveOriginOf above)
    rw [originEpochNat] at eq
    have pulledEpoch := forwardQ.pulledUpHeadState_epoch positive epochQ pulledOk
    have act := (members v member).2.1
    simp only [activeVoters, List.mem_toFinset, pulledEpoch] at act
    rw [← eq, targetEpoch]
    exact act
  -- A counted state above the seed weighs the voters at two thirds, unslashed.
  have quorum : ∀ (P : Root) (Ps W : BeaconState preset fork) (totalW : Gwei),
      ((e.world k).state w).blockStates[P]? = some ⟨fork, Ps⟩ →
      ((e.world k).state w).isAncestor fork ⟨P, .pending⟩ ⟨seed, .pending⟩ = .ok true →
      CountedState ((e.world k).state w) config W →
      (W = Ps ∨ ∃ slot, processSlots config checks Ps slot = .ok W) →
      getCurrentEpoch W = getCurrentEpoch seedState →
      getTotalActiveBalance W = .ok totalW →
      2 * totalW.toNat ≤ 3 * stake (fun v => balanceAt W v.toNat) voters ∧
        ∀ v ∈ voters, (slashedFlagAt W v.toNat).getD false = false := by
    intro P Ps W totalW stored above counted shape epochW totalWOk
    have clean : ∀ v ∈ voters, (slashedFlagAt W v.toNat).getD false = false := fun v member =>
      unslashed w receiver k W receiverBound counted v (members v member).1
    have checkRead := Store.getCheckpointBlock_of_shared_origin reachedQ reachedK anchorSlot sameQK
        targetRead
      originHeldQ originBelow originEpochNat (aboveOriginOf above)
    have epochWEq : getCurrentEpoch W = computeEpochAtSlot preset seedBlock.slot :=
      epochW.trans seedEpochEq
    have drifted := (drift u caller q headQ.root pulled anc target qBound pulledOk targetOk
      ancStored w receiver k P Ps W receiverBound stored checkRead shape
      (by rw [epochWEq]; exact seedLower) (by rw [epochWEq]; omega)
      (UInt64.le_trans (by rw [epochWEq]; exact UInt64.le_of_lt seedLate) receiverHorizon)
      voters totalW total (fun v member => ⟨(members v member).2.1, clean v member⟩) totalWOk
      totalOk).resolve_right (e.not_honestCollision_of_agree agree)
    have reserveLe := quorumReserve_le_pinReserve config pulled anc fin
    exact ⟨by omega, clean⟩
  -- The seed lifts the voting source of each block above it to the receiver's justified epoch.
  have sourceLower := fun tip source above read =>
    includedVotes_votingSource_ge reachedK sound anchorSlot positive window (by omega)
        seedHeld
      seedStored
      (by rw [targetEpoch]; exact callEpochs.1) (by rw [targetEpoch]; exact callEpochs.2)
      seedLower seedUpper seedRead receiverEpochOk seedLate seedVotes active quorum tip source above
      read
  -- Every leaf above the seed votes from the receiver's justified epoch.
  refine ⟨seed, seedBlock, seedHeld, seedAbove, ?_⟩
  intro tip source epoch tipAbove _ sourceOk
  have lower := sourceLower tip source tipAbove sourceOk
  have anchorLower : getCurrentEpoch anchorState ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := by
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchorStore
    have lowerJ := (e.checkpointsAdvance_of_le w (Nat.zero_le k)).1.epoch_le
    simp only [Execution.world_zero, World.initial, anchored w receiver,
      anchorRun.justifiedCheckpointOk] at lowerJ
    exact lowerJ
  have upper := forwardK.votingSource_le_justified sound positive slots anchorLower sourceOk
  have jLe : ((e.world k).state w).justifiedCheckpoint.epoch ≤ target.epoch := by
    rw [targetEpoch, ← sameEpoch]
    exact justifiedLe
  have sourceEq : source.epoch = ((e.world k).state w).justifiedCheckpoint.epoch :=
    UInt64.le_antisymm upper (UInt64.le_trans jLe lower)
  exact .inr (.inl sourceEq)

/-! ## The root in the filtered tree -/

/-- An up-to-date honest receiver passes the justified test above the root. -/
private theorem receiver_source_above_root {anchor : Store preset} {Δ time T : ℕ}
    {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- From Gloas, up to `time`, honest held and justified states have registries within the limit.
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit (e := e) time)
    -- Synchrony with delay `Δ`, the slot timing, and the block and prompt assumptions to `time`.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest duties due by `time` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) time)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores do not hold the parent of the anchor block.
    (anchorParent : AnchorParentAbsent (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time` and `horizon`, honest justified and unrealized justified checkpoints agree.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- Up to `time`, a call's honest voter set keeps its stake in counting states, up to a reserve.
    (drift : QuorumDriftWithin (e := e) horizon time)
    -- Up to `time`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    -- The anchor state's genesis time, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- Up to `time`, a target with an honest quorum at a call is included by the epoch after next.
    (included : TargetIncluded (e := e) time)
    -- Up to `time`, a held justification past the anchor reads each honest finality at or below it.
    (heldReads : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time →
      (e.world j).time ≤ time → ∀ (r : Root) (st : BeaconState preset fork),
      ((e.world j).state b).blockStates[r]? = some ⟨fork, st⟩ →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock fork st.currentJustifiedCheckpoint.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
      .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- After `n` events, the caller's store is up to date.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- By `time`, at the start of the epoch after the target, up-to-date caller stores read a head.
    (rollover : CallRolloverRead (e := e) u n head.root time)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- In the caller's store, each root of `chain` and `root` has a recent realized justification.
    (realized : AcceptedRealizedRecent ((e.world n).state u) fork (chain ++ [root]))
    -- Each such earlier-epoch root is below the head, whose state's justified epoch reaches it.
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) fork config head.root
      (chain ++ [root]))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from `start` from the call through `time`.
    (startCovers : HonestHeadsCover (e := e) start (e.world n).time (time + 1))
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root) :
    -- A held block above the root has every descendant pass the justified test of fork choice.
    JustifiedTestAbove ((e.world k).state w) fork config root := by
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  have forward := e.forwardReachable
    (fun v hv => (anchored v hv) ▸ Store.ForwardReachable.anchor anchorStore)
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨rootBlock, rootFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound descends
  obtain ⟨current, currentOk, -, -⟩ :=
    (forward k w receiver).slots_le_current slots (UInt64.le_of_eq anchorSlot)
  by_cases isEarly : (computeEpochAtSlot preset current).toNat ≤
      (computeEpochAtSlot preset rootBlock.slot).toNat + 1
  · exact early_receiver_source anchorStore sound anchorSlot anchored agree caller realized
      low high receiver atTime
      rootFound currentOk isEarly
  have isLate := Nat.lt_of_not_ge isEarly
  obtain ⟨callSlot, -, callSlotOk, -, -⟩ := id atSlot
  -- The caller holds the root, the same block, at or before its current slot.
  obtain ⟨callerBlock, callerFound⟩ := Store.held_of_isAncestor inputs.2.1
  have same := agree u caller w receiver n k (low.trans high) (atTime ▸ high) root callerBlock
    rootBlock callerFound rootFound
  subst same
  obtain ⟨readSlot, readSlotOk, blocksBelow, -⟩ :=
    (forward n u caller).slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have slotEq := Except.ok.inj (readSlotOk.symm.trans callSlotOk)
  subst slotEq
  have below := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (UInt64.le_iff_toNat_le.mp (blocksBelow root callerBlock callerFound))
  rcases Nat.lt_or_eq_of_le below with lt | eq
  · exact late_previous_receiver_source sync slots positive admitted fits windows params
      ring anchorCtx sound anchorOk inHorizon forkWindow roots
      anchorParent agree selected pinned signed anchorGenesis heldReads caller atSlot headOk inputs
      walk realized realizedHead low high covers receiver atTime ready tree descends strict
      rootFound currentOk readSlotOk
      (UInt64.lt_iff_toNat_lt.mpr (by simpa only [computeEpochAtSlot, UInt64.toNat_div] using lt))
      isLate
  · exact late_current_receiver_source slots positive registries fits prompt votes windows fit
      params
      ring anchorCtx sound anchorOk inHorizon forkWindow roots agree
      selected pinned signed drift unslashed anchorGenesis included caller upToDate atSlot
      headOk rollover inputs walk low high startCovers covers receiver atTime ready tree descends
      strict rootFound currentOk readSlotOk
      (UInt64.toNat_inj.mp (by simpa only [computeEpochAtSlot, UInt64.toNat_div] using eq))
      isLate

/-- Each block above the root reads the receiver's finalized checkpoint. -/
private theorem finalized_read_above_root {anchor : Store preset} {Δ time T : ℕ}
    {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores do not hold the parent of the anchor block.
    (anchorParent : AnchorParentAbsent (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time` and `horizon`, honest justified and unrealized justified checkpoints agree.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- Up to `time`, a held justification past the anchor reads each honest finality at or below it.
    (heldReads : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time →
      (e.world j).time ≤ time → ∀ (r : Root) (st : BeaconState preset fork),
      ((e.world j).state b).blockStates[r]? = some ⟨fork, st⟩ →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock fork st.currentJustifiedCheckpoint.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
      .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- In the caller's store, each root of `chain` and `root` has a recent realized justification.
    (realized : AcceptedRealizedRecent ((e.world n).state u) fork (chain ++ [root]))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root) {tip : Root}
    -- In the receiver's store, `tip` descends from the root.
    (above : ((e.world k).state w).isAncestor fork ⟨tip, .pending⟩ ⟨root, .pending⟩ = .ok true) :
    ((e.world k).state w).getCheckpointBlock fork tip
      ((e.world k).state w).finalizedCheckpoint.epoch =
      .ok ((e.world k).state w).finalizedCheckpoint.root := by
  -- The root's realized justification is at or after that checkpoint, and it reads it.
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  have forward := e.forwardReachable
    (fun v hv => (anchored v hv) ▸ Store.ForwardReachable.anchor anchorStore) k w receiver
  have reached := forward.reachable
  have callerBound : (e.world n).time ≤ time := low.trans high
  have receiverBound : (e.world k).time ≤ time := atTime ▸ high
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨rootBlock, rootFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound descends
  obtain ⟨tipBlock, tipFound, -⟩ := Store.slot_le_of_isAncestor rootFound above
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchorStore
  have unknown := anchorParent w receiver k receiverBound
  by_cases atAnchor : ((e.world k).state w).finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
  -- Finality at the anchor's epoch is the anchor, which every held block reads.
  · obtain ⟨epochEq, rootHash⟩ := reached.finalized_eq_anchor_of_epoch_le atAnchor
    rw [epochEq, ← anchorRun.anchorRoot_eq rootHash]
    exact reached.getCheckpointBlock_anchor anchorSlot anchorBoundary unknown tipFound
      anchorRun.anchorRootOk
  -- A later finality is before the root's epoch.
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have below : ((e.world k).state w).finalizedCheckpoint.epoch.toNat + 1 ≤
      (computeEpochAtSlot preset rootBlock.slot).toNat := by
    by_cases isEarly : (computeEpochAtSlot preset current).toNat ≤
        (computeEpochAtSlot preset rootBlock.slot).toNat + 1
    · rcases forward.finalized_add_two_le_or_anchor sound slots epochOk with old | old
      · omega
      · exact absurd old atAnchor
    · have justifiedLe := UInt64.le_iff_toNat_le.mp (late_justified_le_root slots positive
        fits windows params ring anchorCtx sound anchorOk
        inHorizon forkWindow
        roots agree selected pinned signed caller atSlot headOk inputs walk low high
        covers receiver atTime ready tree descends strict rootFound currentOk (by omega))
      rcases reached.finalized_lt_justified_or_anchor sound with old | old
      · exact absurd old atAnchor
      · have := UInt64.lt_iff_toNat_lt.mp old
        omega
  -- The root's realized justification reads the finality, by the finality reads of held states.
  obtain ⟨callerBlock, callerState, callerFound, callerStored, recent⟩ :=
    realized root (by simp)
  have same := agree u caller w receiver n k callerBound receiverBound root callerBlock
    rootBlock callerFound rootFound
  subst same
  obtain ⟨_, atFork⟩ := reached.block_of_fork rootFound
  obtain ⟨state, stored, -⟩ := reached.blockStatesFromParents (atFork ▸ rootFound)
  have stateEq := e.blockStates_eq anchorStore (anchored u caller)
    (anchored w receiver) (agree u caller w receiver n k callerBound receiverBound)
    callerStored stored
  subst stateEq
  -- The checkpoint block of `tip` at the receiver's finalized epoch is the finalized root.
  have finalLe : ((e.world k).state w).finalizedCheckpoint.epoch ≤
      callerState.currentJustifiedCheckpoint.epoch := UInt64.le_iff_toNat_le.mpr (by omega)
  have later : getCurrentEpoch anchorState < callerState.currentJustifiedCheckpoint.epoch :=
    UInt64.lt_of_lt_of_le (UInt64.not_le.mp atAnchor) finalLe
  have finalRead := heldReads w receiver w receiver k k receiverBound receiverBound root
    callerState stored later finalLe
  obtain ⟨anchorKey, -, anchorFound⟩ := reached.anchor_known
  have nonzero := roots w receiver k receiverBound anchorKey ⟨fork, anchorBlock⟩ anchorFound
  rcases reached.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot) positive
      window stored (.inl (by simp)) later with ⟨rootRead, -⟩ | zero
  swap
  · rw [reached.anchorState_root, Except.ok.injEq] at zero
    exact absurd zero nonzero
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary, computeStartSlotAtEpoch preset
      ((e.world k).state w).finalizedCheckpoint.epoch = .ok boundary := by
    have split := finalRead
    unfold Store.getCheckpointBlock at split
    obtain ⟨boundary, boundaryOk, -⟩ := bind_ok_iff.mp split
    exact ⟨boundary, mapError_ok_iff.mp boundaryOk⟩
  have boundaryLe : boundary ≤ callerBlock.slot := by
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    have epochNat : (computeEpochAtSlot preset callerBlock.slot).toNat =
        callerBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
    rw [epochNat] at below
    have mono := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat below
    have back := Nat.div_mul_le_self callerBlock.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    apply UInt64.le_iff_toNat_le.mpr
    rw [boundaryNat]
    rw [Nat.add_mul, Nat.one_mul] at mono
    omega
  exact Store.getCheckpointBlock_of_isAncestor rootFound above boundaryOk boundaryLe
    ((Store.getCheckpointBlock_trans rootRead finalLe).trans finalRead)

/-- The root is in the receiver's filtered tree, given the finality reads of held states. -/
private theorem root_mem_filtered_of_reads {anchor : Store preset} {Δ time T : ℕ}
    {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- From Gloas, up to `time`, honest held and justified states have registries within the limit.
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit (e := e) time)
    -- Synchrony with delay `Δ`, the slot timing, and the block and prompt assumptions to `time`.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest duties due by `time` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) time)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores do not hold the parent of the anchor block.
    (anchorParent : AnchorParentAbsent (e := e) time)
    -- Up to `time`, honest stores agree on the blocks that they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to `time` and `horizon`, honest justified and unrealized justified checkpoints agree.
    (selected : SelectedCheckpointsAgree (e := e) horizon time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- Up to `time`, a call's honest voter set keeps its stake in counting states, up to a reserve.
    (drift : QuorumDriftWithin (e := e) horizon time)
    -- Up to `time`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    -- The anchor state's genesis time, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- Up to `time`, a target with an honest quorum at a call is included by the epoch after next.
    (included : TargetIncluded (e := e) time)
    -- Up to `time`, a held justification past the anchor reads each honest finality at or below it.
    (heldReads : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time →
      (e.world j).time ≤ time → ∀ (r : Root) (st : BeaconState preset fork),
      ((e.world j).state b).blockStates[r]? = some ⟨fork, st⟩ →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock fork st.currentJustifiedCheckpoint.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
      .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- After `n` events, the caller's store is up to date.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- By `time`, at the start of the epoch after the target, up-to-date caller stores read a head.
    (rollover : CallRolloverRead (e := e) u n head.root time)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- In the caller's store, each root of `chain` and `root` has a recent realized justification.
    (realized : AcceptedRealizedRecent ((e.world n).state u) fork (chain ++ [root]))
    -- Each such earlier-epoch root is below the head, whose state's justified epoch reaches it.
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) fork config head.root
      (chain ++ [root]))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from `start` from the call through `time`.
    (startCovers : HonestHeadsCover (e := e) start (e.world n).time (time + 1))
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T) {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root) :
    -- The pending node of the root is in the receiver's filtered tree.
    (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes := by
  -- A viable leaf above the block of the justified test keeps the root in the tree.
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  have src := receiver_source_above_root positive registries dutyCtx votes
      windows fit params ring anchorCtx sound anchorOk
      inHorizon forkWindow
      roots anchorParent agree selected pinned signed drift unslashed anchorGenesis
      included heldReads caller upToDate atSlot headOk rollover inputs walk realized
      realizedHead low high startCovers covers receiver atTime ready tree descends strict
  obtain ⟨top, topBlock, topFound, topAbove, sourceOk⟩ := src
  have reached := e.reachable (fun v hv => (anchored v hv) ▸ Store.ReachableAt.anchor anchorStore)
    k w receiver
  have lower := reached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (anchorParent w receiver k (atTime ▸ high))
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨rootBlock, rootFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound descends
  have rootPath := (Store.isAncestor_iff (lower := lower) justifiedFound rfl
    descends).mp rfl
  have topPath := (Store.isAncestor_iff (lower := lower) rootFound rfl topAbove).mp rfl
  obtain ⟨leaf, leafBlock, leafFound, leafPath, ⟨verdict, read⟩, member⟩ :=
    Store.exists_leaf_above_mem_filterNodeTree (lower := lower)
      (fun gloas => reached.fullParentsVerified (anchorParent w receiver k (atTime ▸ high)) gloas)
      rootFound topFound
        rootPath topPath
      tree
  have leafTop := Store.isAncestor_of_blockTree_ancestor (fork := fork) leafFound topFound
    leafPath
  have leafRoot := Store.isAncestor_of_blockTree_ancestor (fork := fork) leafFound rootFound
    (topPath.trans leafPath)
  have reads := read
  unfold Store.isViableLeaf at reads
  obtain ⟨epoch, epochOk, reads⟩ := bind_ok_iff.mp reads
  obtain ⟨voting, votingOk, -⟩ := bind_ok_iff.mp reads
  apply member
  rw [read, Store.isViableLeaf_eq_true read epochOk votingOk (sourceOk leaf voting epoch leafTop
      epochOk
    votingOk) (.inr (finalized_read_above_root slots positive fits windows params ring
        anchorCtx sound anchorOk inHorizon forkWindow roots anchorParent
        agree selected pinned signed heldReads caller atSlot headOk inputs walk realized low high
        covers receiver atTime ready tree descends strict leafRoot))]

/-- At a time T, the confirmed root of a call is in the filtered tree of an honest store. -/
theorem Execution.rootInFilteredTree_of_checked [DecidablePred (· ∈ J)]
    {anchor : Store preset} {Δ time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    -- The genesis state `g` reaches the anchor state by a run.
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (keys : ¬ LegacyKeyCollision pre.legacyKeys)
    -- Synchrony with delay `Δ`, the slot timing, and the block and prompt assumptions to `time`.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest duties due by `time` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) time)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, the current epoch of each honest store is at most the horizon.
    (inHorizon : HonestStoreEpochsBounded (e := e) horizon time)
    -- The next fork, if any, starts after the horizon of the honest stores.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- From Gloas, the anchor's registry has room for each epoch's pending deposits to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, honest stores do not hold the parent of the anchor block.
    (anchorParent : AnchorParentAbsent (e := e) time)
    -- Up to `time`, an honest voter set of a call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinned (e := e) anchorEpoch margin 0 time)
    -- Up to `time`, an up-to-date honest store justified past `anchorEpoch` has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    -- Up to `time`, a call's honest voter set keeps its stake in counting states, up to a reserve.
    (drift : QuorumDriftWithin (e := e) horizon time)
    -- Up to `time`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    -- Up to `time`, eligible held states have more than 3/2 of one increment in active stake.
    (floor : HeldTerminalStakeFloor (e := e) horizon time)
    -- The anchor state's genesis time, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The preset meets the conditions of the direct safety proof.
    (params : DirectSafety.Parameters preset)
    -- The genesis state `g` is built from deposits.
    (genesis : Genesis config checks g)
    -- Up to `time`, every run to a held honest state meets the stake floor of direct safety.
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    -- Up to `time`, a target with an honest quorum at a call is included by the epoch after next.
    (included : TargetIncluded (e := e) time)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- After `n` events, the caller's store is up to date.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The call happens at the start of the caller's current slot.
    (atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    -- The caller's head is `head`.
    {chain later : List Root} (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- By `time`, at the start of the epoch after the target, up-to-date caller stores read a head.
    (rollover : CallRolloverRead (e := e) u n head.root time)
    -- The checkpoint inputs hold for the call that confirmed `root` from `start`.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      start root)
    -- The walk from the head back to `start` passes `root`.
    (walk : ((e.world n).state u).getAncestorRoots head.root start = .ok (chain ++ root :: later))
    -- In the caller's store, each root of `chain` and `root` has a recent realized justification.
    (realized : AcceptedRealizedRecent ((e.world n).state u) fork (chain ++ [root]))
    -- Each such earlier-epoch root is below the head, whose state's justified epoch reaches it.
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) fork config head.root
      (chain ++ [root]))
    -- The call is at `T` or before.
    (low : (e.world n).time ≤ T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- Every up-to-date honest head descends from `start` from the call through `time`.
    (startCovers : HonestHeadsCover (e := e) start (e.world n).time (time + 1))
    -- Every up-to-date honest head descends from the root from the call until before `T`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} {nodes : List ForkChoiceNode}
    -- The receiver's store is read after `k` events, at `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date then.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's filtered tree is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes)
    -- In the receiver's store, the root descends from the justified block.
    (descends : ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true)
    -- The root is not the receiver's justified block.
    (strict : root ≠ ((e.world k).state w).justifiedCheckpoint.root) :
    -- The pending node of the root is in the receiver's filtered tree.
    (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∨
      -- Or two honest stores collide on a root by `time`.
      HonestCollision (e := e) time ∨
      -- Or an honest finality conflicts with the justification of a held state, with evidence.
      HeldStateFinalityEvidence (e := e) pre time ∨
        -- Or two honest stores hold different justified checkpoints of one epoch, with evidence.
        CrossStoreJustifiedEvidence (e := e) pre time := by
  -- Honest stores hold only states before the next fork, from the horizon.
  have upgrade := e.heldStatesBeforeUpgrade_of_bounded anchorCtx.anchored anchorCtx.start
    anchorCtx.anchorSlot dutyCtx.slots fit.positive forkWindow inHorizon
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchorStore, anchorSlot, anchorBoundary, anchored⟩ := anchorCtx
  have positive := fit.positive
  have registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit (e := e) time :=
    fun gloas => e.honestRegistries_of_room slots gloas anchorStore anchored
      (UInt64.le_of_eq anchorSlot) sound inHorizon (room gloas)
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases e.selectedCheckpointsAgree_or_evidence
      (keys := keys) anchorStore anchored anchorSlot roots anchorParent
      params genesis pre upgrade enough floor with selected | crossEvidence
  swap
  · exact .inr (.inr (.inr crossEvidence))
  rcases Execution.heldFinality_or_evidence
      (keys := keys) pre anchorStore anchored sound anchorSlot
      anchorBoundary slots inHorizon roots anchorParent params genesis upgrade enough floor with
    heldReads | evidence
  · exact .inl (root_mem_filtered_of_reads positive registries dutyCtx votes
      windows fit params ring anchorCtx sound anchorOk
      inHorizon forkWindow
      roots anchorParent agree selected pinned signed drift unslashed anchorGenesis
      included heldReads caller upToDate atSlot headOk rollover inputs walk realized
      realizedHead low high startCovers covers receiver atTime ready tree descends strict)
  · exact .inr (.inr (.inl evidence))

end EthLib.Consensus.Models.Network
