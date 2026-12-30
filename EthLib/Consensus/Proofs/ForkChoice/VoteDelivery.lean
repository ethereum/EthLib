module

public import EthLib.Consensus.Proofs.ForkChoiceNetworkModel
public import EthLib.Consensus.Proofs.ForkChoice.VoteRecords
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Conditional delivery of accepted votes

Under synchrony, an honest receiver sees an honest vote one delay after it was sent.

An up-to-date receiver that accepts the attestation records its signer's vote.

The receiver retains a vote of at least that rank at every later event.

Acceptance and agreement on the indexed attestation are explicit hypotheses.

The network model and voting time follow [arXiv 2405.00549v4, Sections 2 and 3.1][fcr].

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64

variable {preset : Preset} {fork : Fork}
variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- At the attestation deadline of a slot, a store whose clock shows that time is in that slot.

The store uses the same genesis time, and the deadline must fall inside the slot. -/
theorem getCurrentSlot_of_attestationDeadline {store : Store preset fork} {slot : Slot}
    {time : ℕ} {due : UInt64} (genesis : store.genesisTimeMs = genesisTimeMs)
    (clock : store.timeMs.toNat = time)
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot time)
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS) :
    store.getCurrentSlot config = .ok slot := by
  obtain ⟨startTime, due', startOk, dueOk', timeEq⟩ := deadline
  rw [dueOk, Except.ok.injEq] at dueOk'
  subst due'
  unfold Store.getCurrentSlot
  rw [genesis]
  exact mapError_ok_iff.mpr (computeSlotAtTimeMs_inside startOk (clock.trans timeEq) inSlot)

/-- A duty vote names the head used by its voter and a block no later than its duty slot. -/
theorem VoteAt.data_head {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {v : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J) {slot : Slot}
    {committeeIndex : CommitteeIndex} {time n : ℕ} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `time`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex time n attestation indexed)
    -- The time `time` is the attestation deadline of the duty slot.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot time) {due : UInt64}
    -- An attestation is due `due` milliseconds into a slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- That offset is less than the slot duration.
    (inSlot : due < config.SLOT_DURATION_MS) :
    -- The vote is for the duty slot.
    attestation.data.slot = slot ∧
      -- Its target epoch is the epoch of the duty slot.
      attestation.data.target.epoch = computeEpochAtSlot preset slot ∧
      -- The voter's store at event `n` computes a head `head`.
      ∃ head block, ((e.world n).state v).getHead config = .ok head ∧
        -- That store holds a block `block` at the root of the head.
        ((e.world n).state v).blocks[head.root]? = some block ∧
        -- The vote names the root of the head.
        attestation.data.beaconBlockRoot = head.root ∧
        -- That block is at or before the duty slot.
        block.slot ≤ slot := by
  have current : ((e.world n).state v).getCurrentSlot config = .ok slot :=
    getCurrentSlot_of_attestationDeadline vote.genesis vote.upToDate.1 deadline dueOk inSlot
  have forward := e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) n v honest
  have positive : 0 < config.SLOT_DURATION_MS := by
    have := UInt64.lt_iff_toNat_lt.mp inSlot
    exact UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
  obtain ⟨currentSlot, currentOk, blocks, states⟩ :=
    forward.slots_le_current positive anchorSlot
  rw [current, Except.ok.injEq] at currentOk
  subst currentSlot
  obtain ⟨head, block, headState, state, headOk, known, stateOk, advanced, made⟩ :=
    vote.honestData
  have stateBound : headState.slot ≤ slot :=
    states head.root headState (Store.blockState_ok_iff.mp stateOk)
  have atSlot : state.slot = slot := by
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, advanced⟩ | ⟨late, rfl⟩
    · exact (processSlots_slot advanced).2
    · exact UInt64.le_antisymm stateBound late
  obtain ⟨-, -, dataSlot, dataRoot, -, epoch⟩ := getAttestationData_eq_ok_iff.mp made
  exact ⟨dataSlot.trans atSlot, by simpa [getCurrentEpoch, atSlot] using epoch,
    head, block, headOk, known, dataRoot, blocks head.root block known⟩

/-- An honest vote names its voter's head checkpoint, given history reads that agree with walks. -/
private theorem HonestVoteData.target_read_of_history {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {data : AttestationData}
    -- The anchor block is at an epoch boundary, or its state is no later than the target epoch.
    (after : isStartSlotAtEpoch preset anchorBlock.slot = .ok true ∨
      ∀ first, computeStartSlotAtEpoch preset data.target.epoch = .ok first →
        anchorState.slot ≤ first)
    {slot : Slot} {committeeIndex : CommitteeIndex}
    -- The store makes the vote as an honest validator.
    (made : HonestVoteData config checks store slot committeeIndex data)
    -- A target read in lookahead from the head state after the anchor slot agrees with the walk.
    (history : ∀ {head : ForkChoiceNode} {block : BeaconBlock preset fork}
      {headState state : BeaconState preset fork} {first : Slot},
      store.getHead config = .ok head → store.blocks[head.root]? = some block →
      store.blockStates[head.root]? = some headState →
      lookaheadState config checks headState slot = .ok state →
      getBlockRootAtSlot state first = .ok data.target.root → anchorState.slot ≤ first →
      (·.root) <$> store.getAncestor { root := head.root } first = .ok data.target.root) :
    -- The store computes a head `head`.
    ∃ head, store.getHead config = .ok head ∧
      -- The checkpoint block of `head` at the target epoch is the target root.
      store.getCheckpointBlock head.root data.target.epoch = .ok data.target.root := by
  obtain ⟨head, block, headState, state, headOk, found, stored, advanced, dataOk⟩ := made
  refine ⟨head, headOk, ?_⟩
  have stored' := Store.blockState_ok_iff.mp stored
  obtain ⟨-, boundary, -, -, -, epoch⟩ := getAttestationData_eq_ok_iff.mp dataOk
  have headLe : block.slot ≤ state.slot := by
    have le := Store.Reachable.slot_le_of_blockState
      (UInt64.le_of_eq anchorSlot) reachable found stored'
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, advanced⟩ | ⟨-, rfl⟩
    · exact UInt64.le_trans le (UInt64.le_of_lt (by
        have bounds := processSlots_slot advanced
        exact bounds.2 ▸ bounds.1))
    · exact le
  have anchorLe : anchorState.slot ≤ state.slot := by
    have le := reachable.anchorSlot_le_of_blockState stored'
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, advanced⟩ | ⟨-, rfl⟩
    · have bounds := processSlots_slot advanced
      rw [bounds.2]
      exact UInt64.le_trans le (UInt64.le_of_lt bounds.1)
    · exact le
  let first := state.slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH
  have firstOk : computeStartSlotAtEpoch preset data.target.epoch = .ok first := by
    rw [epoch]
    exact computeStartSlotAtEpoch_computeEpochAtSlot state.slot
  unfold Store.getCheckpointBlock
  rw [firstOk]
  simp only [Except.mapError, bind, Except.bind]
  change (·.root) <$> store.getAncestor ⟨head.root, .pending⟩ first = _
  rcases getEpochBoundaryBlockRoot_eq_ok_iff.mp boundary with ⟨onBoundary, targetEq⟩ | ⟨-, read⟩
  · have eq : first = state.slot := div_mul_eq_self_iff.mpr onBoundary
    rw [eq, Store.getAncestor_of_le (node := ⟨head.root, .pending⟩) found headLe]
    simp [targetEq]
  · have read' : getBlockRootAtSlot state first = .ok data.target.root := by
      unfold getBlockRoot at read
      rw [← epoch, firstOk] at read
      exact read
    have firstAfter : anchorState.slot ≤ first := by
      rcases after with anchorAtBoundary | after
      · exact le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch
          (by rw [← anchorSlot]; exact anchorAtBoundary) anchorLe
          (computeStartSlotAtEpoch_computeEpochAtSlot state.slot)
      · exact after first firstOk
    exact history headOk found stored' advanced read' firstAfter

/-- An honest vote whose head is not the anchor block names the checkpoint of its voter's head. -/
theorem HonestVoteData.target_read_of_ne_anchor {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Nonzero state roots prevent repeated header filling.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      block.stateRoot ≠ Vector.replicate 32 0)
    {slot : Slot} {committeeIndex : CommitteeIndex} {data : AttestationData}
    -- The store makes the vote as an honest validator.
    (made : HonestVoteData config checks store slot committeeIndex data)
    -- The anchor state is no later than the first slot of the target epoch.
    (after : ∀ first, computeStartSlotAtEpoch preset data.target.epoch = .ok first →
      anchorState.slot ≤ first)
    -- The block of the head is not the anchor block.
    (notAnchor : ∀ head block, store.getHead config = .ok head →
      store.blocks[head.root]? = some block → block ≠ anchorBlock) :
    -- The store computes a head `head`.
    ∃ head, store.getHead config = .ok head ∧
      -- The checkpoint block of `head` at the target epoch is the target root.
      store.getCheckpointBlock head.root data.target.epoch = .ok data.target.root :=
  made.target_read_of_history reachable anchorSlot (.inr after)
    fun headOk _ stored advanced read later =>
      reachable.lookahead_history_ancestor_of_ne_anchor (UInt64.le_of_eq anchorSlot) nonzero
        stored (fun block known => notAnchor _ block headOk known) advanced read later .pending

/-- An honest vote names the checkpoint obtained by walking its voter's head. -/
theorem HonestVoteData.target_read {store other : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor starts at an epoch boundary.
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Nonzero state roots prevent repeated header filling.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      block.stateRoot ≠ Vector.replicate 32 0)
    {slot : Slot} {committeeIndex : CommitteeIndex} {data : AttestationData}
    -- The store makes the vote as an honest validator.
    (made : HonestVoteData config checks store slot committeeIndex data)
    -- Some store `other` reachable from the same anchor must hold the target block.
    (holder : Store.Reachable config anchorState anchorBlock other)
    {targetBlock : BeaconBlock preset fork}
    -- The store `other` holds a block at the target root.
    (known : other.blocks[data.target.root]? = some targetBlock) :
    -- The store computes a head `head`.
    ∃ head, store.getHead config = .ok head ∧
      -- The checkpoint block of `head` at the target epoch is the target root.
      store.getCheckpointBlock head.root data.target.epoch = .ok data.target.root :=
  made.target_read_of_history reachable anchorSlot (.inl anchorAtBoundary)
    fun _ _ stored advanced read later =>
      -- The anchor store does not tie the latest header to the anchor block, so a holder is needed.
      reachable.lookahead_history_ancestor_of_held (UInt64.le_of_eq anchorSlot) nonzero holder
        stored known advanced read later .pending

/-- An honest duty vote names the checkpoint obtained by walking its voted head. -/
theorem VoteAt.data_target {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor starts at an epoch boundary.
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {v : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J) {slot : Slot}
    {committeeIndex : CommitteeIndex} {time n : ℕ} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `time`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex time n attestation indexed)
    -- No block of the voter's store has a zero state root, which prevents repeated header filling.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork),
      ((e.world n).state v).blocks[root]? = some block →
        block.stateRoot ≠ Vector.replicate 32 0) :
    -- The voter's store gives the target root as the voted block's checkpoint at the target epoch.
    ((e.world n).state v).getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root := by
  have reachable := e.reachable
    (fun u hu => (start u hu) ▸ Store.Reachable.anchor anchored) n v honest
  -- The voter reads its own attestation, so it holds the target block.
  have known : ∃ targetBlock,
      ((e.world n).state v).blocks[attestation.data.target.root]? = some targetBlock := by
    obtain ⟨withTarget, targetState, storing, reading, -⟩ := vote.reads
    rcases Store.storeTargetCheckpointState_eq_ok_iff.mp storing with ⟨-, rfl⟩ | ⟨_, -, computed, -⟩
    · obtain ⟨base, _, held, -⟩ := reachable.checkpointStatesFromBlocks
        (Store.checkpointState_ok_iff.mp reading)
      exact reachable.known_of_blockState held
    · unfold Store.computeCheckpointState Store.blockStateAtEpoch at computed
      simp only [bind_ok_iff] at computed
      obtain ⟨base, held, -⟩ := computed
      exact reachable.known_of_blockState (Store.blockState_ok_iff.mp held)
  obtain ⟨targetBlock, targetKnown⟩ := known
  obtain ⟨head, headOk, read⟩ := vote.honestData.target_read reachable anchorSlot
    anchorAtBoundary nonzero reachable targetKnown
  -- The vote names the same head.
  obtain ⟨head', _, _, _, headOk', -, -, -, made⟩ := vote.honestData
  rw [headOk, Except.ok.injEq] at headOk'
  subst head'
  rw [(getAttestationData_eq_ok_iff.mp made).2.2.2.1]
  exact read

/-- Processing through a time supplies processing through every earlier time. -/
theorem Prompt.of_le {last later : ℕ} (prompt : Prompt e later) (le : last ≤ later) :
    Prompt e last :=
  fun w honest slot start startOk started bounded =>
    prompt w honest slot start startOk started (bounded.trans le)

/-- A fitting delay leaves time to process a duty vote before the next slot boundary. -/
theorem DelayFits.before_boundary {Δ : ℕ}
    -- The delay `Δ` fits between each attestation deadline and the start of the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    {slot next : Slot} {start following : UInt64} {time : ℕ}
    -- The slot `next` follows `slot`, without overflow.
    (nextOk : addChecked slot 1 = .ok next)
    -- Slot `slot` starts at time `start`.
    (startOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok start)
    -- Slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- The time `time` is the attestation deadline of `slot`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot time) :
    -- The deadline plus the delay is less than the start of slot `next`.
    time + Δ < following.toNat := by
  obtain ⟨start', due, startOk', dueOk, timeEq⟩ := deadline
  rw [startOk, Except.ok.injEq] at startOk'
  subst start'
  rw [timeEq]
  exact fits.2 slot next start due following nextOk startOk dueOk followingOk

/-- The start of a later slot is more than one delay after the start of an earlier slot. -/
theorem DelayFits.start_add_lt_of_lt {Δ : ℕ} (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ)
    {slot current : Slot} {begin currentBegin : UInt64} (later : slot < current)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (currentOk : computeTimeAtSlotMs config genesisTimeMs current = .ok currentBegin) :
    begin.toNat + Δ < currentBegin.toNat := by
  obtain ⟨nextOk, following, followingOk, followingLe⟩ := nextSlotStart_le_of_slotAtTime
    (computeSlotAtTimeMs_computeTimeAtSlotMs slots currentOk) later
  obtain ⟨due, dueOk⟩ := fits.1
  have fit := fits.2 slot (slot + 1) begin due following nextOk beginOk dueOk followingOk
  omega

/-- A past slot's attestation deadline plus the delay is at most the current clock.

The slot after the deadline's starts at or before the clock.

A fitting delay puts the deadline plus the delay before the start of that slot. -/
theorem DelayFits.deadline_add_le {Δ time : ℕ} {slot current : Slot} {clock : UInt64}
    (fits : DelayFits fork config genesisTimeMs Δ)
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot time)
    (currentOk : computeSlotAtTimeMs config genesisTimeMs clock = .ok current)
    (past : slot < current) : time + Δ ≤ clock.toNat := by
  have ⟨start, _, startOk, _, _⟩ := deadline
  obtain ⟨nextOk, following, followingOk, followingLe⟩ :=
    nextSlotStart_le_of_slotAtTime currentOk past
  have before := fits.before_boundary nextOk startOk followingOk deadline
  omega

/-- A fitting delay places the attestation deadline inside each representable slot. -/
theorem DelayFits.due_lt_slot {Δ : ℕ}
    -- The delay `Δ` fits between each attestation deadline and the start of the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    {slot next : Slot} {start following due : UInt64}
    -- The slot `next` follows `slot`, without overflow.
    (nextOk : addChecked slot 1 = .ok next)
    -- Slot `slot` starts at time `start`.
    (startOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok start)
    -- Slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- An attestation is due `due` milliseconds into a slot.
    (dueOk : getAttestationDueMs config fork = .ok due) :
    -- That offset is less than the slot duration.
    due < config.SLOT_DURATION_MS := by
  have before := fits.2 slot next start due following nextOk startOk dueOk followingOk
  obtain ⟨start', startOk', startNat, _⟩ := exists_timeAtSlotMs_of_le
    (UInt64.le_refl slot) startOk
  obtain ⟨following', followingOk', followingNat, _⟩ := exists_timeAtSlotMs_of_le
    (UInt64.le_refl next) followingOk
  rw [startOk, Except.ok.injEq] at startOk'
  rw [followingOk, Except.ok.injEq] at followingOk'
  subst start'
  subst following'
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at nextNat
  rw [nextNat, Nat.add_mul, Nat.one_mul] at followingNat
  exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- Honest stores at ordered times have ordered current slots. -/
theorem Execution.currentSlot_le_of_time_le {anchor : Store preset fork}
    -- Every honest store starts as the same store `anchor`.
    (anchored : ∀ w ∈ J, e.start w = anchor)
    {u w : ValidatorIndex}
    -- The caller `u` is honest.
    (callerHonest : u ∈ J)
    -- The receiver `w` is honest.
    (receiverHonest : w ∈ J) {n k : Nat}
    -- The time of event `n` is at most the time of event `k`.
    (later : (e.world n).time ≤ (e.world k).time)
    -- The receiver's store at event `k` is up to date.
    (updated : UpToDate config checks sources (e.world k).time
      ((e.world k).view w) ((e.world k).state w))
    {slot current : Slot}
    -- The current slot of the caller's store at event `n` is `slot`.
    (callerSlot : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The current slot of the receiver's store at event `k` is `current`.
    (receiverSlot : ((e.world k).state w).getCurrentSlot config = .ok current) :
    -- The caller's slot is at most the receiver's slot.
    slot ≤ current := by
  have callerClock := e.clock_bounds u n
  have receiverClock := e.clock_bounds w k
  rw [anchored u callerHonest] at callerClock
  rw [anchored w receiverHonest] at receiverClock
  have clockLe : ((e.world n).state u).timeMs ≤ ((e.world k).state w).timeMs := by
    have initial := UInt64.le_iff_toNat_le.mp receiverClock.2.1
    have now := updated.1
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have callerRead := mapError_ok_iff.mp callerSlot
  have receiverRead := mapError_ok_iff.mp receiverSlot
  change computeSlotAtTimeMs config _ _ = .ok slot at callerRead
  change computeSlotAtTimeMs config _ _ = .ok current at receiverRead
  rw [callerClock.1] at callerRead
  rw [receiverClock.1] at receiverRead
  exact computeSlotAtTimeMs_mono clockLe callerRead receiverRead

/-- Honest stores at ordered times have ordered predecessor slots. -/
theorem Execution.previousSlot_le_of_time_le {anchor : Store preset fork}
    -- Every honest store starts as the same store `anchor`.
    (anchored : ∀ w ∈ J, e.start w = anchor)
    {u w : ValidatorIndex}
    -- The caller `u` is honest.
    (callerHonest : u ∈ J)
    -- The receiver `w` is honest.
    (receiverHonest : w ∈ J) {n k : Nat}
    -- The time of event `n` is at most the time of event `k`.
    (later : (e.world n).time ≤ (e.world k).time)
    -- The receiver's store at event `k` is up to date.
    (updated : UpToDate config checks sources (e.world k).time
      ((e.world k).view w) ((e.world k).state w))
    {slot current oldLast last : Slot}
    -- The current slot of the caller's store at event `n` is `slot`.
    (callerSlot : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The current slot of the receiver's store at event `k` is `current`.
    (receiverSlot : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The slot before `slot` is `oldLast`, without underflow.
    (callerLast : subChecked slot 1 = .ok oldLast)
    -- The slot before `current` is `last`, without underflow.
    (receiverLast : subChecked current 1 = .ok last) :
    -- The caller's previous slot is at most the receiver's previous slot.
    oldLast ≤ last := by
  have slots := e.currentSlot_le_of_time_le anchored callerHonest receiverHonest later updated
    callerSlot receiverSlot
  have := (subChecked_ok_iff.mp callerLast).2
  have := (subChecked_ok_iff.mp receiverLast).2
  have := UInt64.le_iff_toNat_le.mp slots
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- Prompt processing supplies both receiver events around a duty's next slot boundary. -/
theorem Execution.exists_duty_boundaries {Δ : ℕ}
    {slot next : Slot} {start following : UInt64} {time : ℕ}
    -- The delay `Δ` fits between each attestation deadline and the start of the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest receivers are up to date at and just before each slot start up to `following`.
    (prompt : Prompt e following.toNat)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- The slot `next` follows `slot`, without overflow.
    (nextOk : addChecked slot 1 = .ok next)
    -- Slot `slot` starts at time `start`.
    (startOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok start)
    -- Slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- The time `time` is the attestation deadline of `slot`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot time)
    -- The execution starts at or before the deadline.
    (started : e.startTime ≤ time) :
    -- Some event `k` is one millisecond before the start of slot `next`.
    (∃ k, (e.world k).time + 1 = following.toNat ∧
      -- That event is at least a delay after the deadline.
      time + Δ ≤ (e.world k).time ∧
      -- The receiver's store at that event is up to date.
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w)) ∧
    -- Some event `k` is at the start of slot `next`.
    (∃ k, (e.world k).time = following.toNat ∧
      -- The receiver's store at that event is up to date.
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w)) := by
  have before := fits.before_boundary nextOk startOk followingOk deadline
  have startedBefore : e.startTime < following.toNat := by omega
  obtain ⟨boundary, preboundary⟩ :=
    prompt w receiver next following followingOk startedBefore.le (Nat.le_refl _)
  obtain ⟨k, atTime, current⟩ := preboundary startedBefore
  exact ⟨⟨k, atTime, by omega, current⟩, boundary⟩

/-- Every honest store runs on the genesis time of any one honest store.

All honest stores start from the same anchor, and no move changes the genesis time. -/
theorem Execution.genesisTimeMs_eq_of_honest {anchor : Store preset fork}
    (start : ∀ u ∈ J, e.start u = anchor)
    {v : ValidatorIndex} (honest : v ∈ J) {i : ℕ}
    (genesis : ((e.world i).state v).genesisTimeMs = genesisTimeMs)
    {w : ValidatorIndex} (receiver : w ∈ J) :
    ∀ j, ((e.world j).state w).genesisTimeMs = genesisTimeMs := by
  intro j
  have left := (e.clock_bounds v i).1
  have right := (e.clock_bounds w j).1
  rw [start v honest] at left
  rw [start w receiver] at right
  exact right.trans (left.symm.trans genesis)

/-- A store that is up to date at the start of a slot is at that slot. -/
theorem Execution.getCurrentSlot_of_slot_start
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    {w : ValidatorIndex} {j : ℕ} {slot : Slot} {begin : UInt64}
    -- The store of `w` at event `j` runs on the genesis time `genesisTimeMs`.
    (genesis : ((e.world j).state w).genesisTimeMs = genesisTimeMs)
    -- Slot `slot` starts at time `begin`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    -- Event `j` is at time `begin`.
    (atTime : (e.world j).time = begin.toNat)
    -- The store of `w` at event `j` is up to date.
    (upToDate : UpToDate config checks sources (e.world j).time ((e.world j).view w)
      ((e.world j).state w)) :
    -- The current slot of that store is `slot`.
    ((e.world j).state w).getCurrentSlot config = .ok slot := by
  unfold Store.getCurrentSlot
  rw [genesis]
  have clock : ((e.world j).state w).timeMs = begin := UInt64.toNat_inj.mp (upToDate.1.trans atTime)
  rw [clock]
  exact mapError_ok_iff.mpr (computeSlotAtTimeMs_computeTimeAtSlotMs slots beginOk)

/-- A duty inside a complete slot interval has a valid committee vote before the delivery cutoff. -/
theorem Execution.exists_voteAt_of_duty_interval {Δ : ℕ} {first time : ℕ}
    {begin last slot : Slot}
    -- Assigned honest validators vote in `[begin, last)`, with votes that pass the committee check.
    (votes : VotesInSlots e begin last)
    -- The delay `Δ` fits between each attestation deadline and the start of the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    {beginTime endTime : UInt64}
    -- Slot `begin` starts at time `beginTime`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    -- Slot `last` starts at time `endTime`.
    (endOk : computeTimeAtSlotMs config genesisTimeMs last = .ok endTime)
    -- The execution starts at or before the time `first`.
    (started : e.startTime ≤ first)
    -- The time `first` is at or before the start of slot `begin`.
    (fresh : first ≤ beginTime.toNat)
    -- The start of slot `last` is at or before the time `time`.
    (complete : endTime.toNat ≤ time)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {committeeIndex : CommitteeIndex}
    -- The duty slot is at or after `begin`.
    (afterBegin : begin ≤ slot)
    -- The duty slot is before `last`.
    (beforeEnd : slot < last)
    -- The validator sits in the committee `committeeIndex` of the duty slot.
    (duty : assignment.committee v slot = some committeeIndex) :
    -- The duty has a next slot, two slot starts, a deadline, and a vote at an event `n`.
    ∃ next start following deadline n attestation indexed,
      -- The slot `next` follows the duty slot, without overflow.
      addChecked slot 1 = .ok next ∧
      -- The duty slot starts at time `start`.
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start ∧
      -- Slot `next` starts at time `following`.
      computeTimeAtSlotMs config genesisTimeMs next = .ok following ∧
      -- The time `deadline` is the attestation deadline of the duty slot.
      IsAttestationDeadline fork config genesisTimeMs slot deadline ∧
      -- The deadline is at or after the time `first`.
      first ≤ deadline ∧
      -- The deadline plus the delay is less than the start of slot `next`.
      deadline + Δ < following.toNat ∧
      -- The start of slot `next` is at or before the time `time`.
      following.toNat ≤ time ∧
      -- At event `n` and the deadline, the validator sends `attestation` as its vote for the duty.
      VoteAt e v slot committeeIndex deadline n attestation indexed ∧
      -- The committee check passes whenever the voter's store reads the target state.
      VoteCommittees (config := config) (checks := checks)
        ((e.world n).state v) attestation := by
  have slotLt := UInt64.lt_iff_toNat_lt.mp beforeEnd
  have lastBound := last.toNat_lt
  have nextBound : slot.toNat + (1 : UInt64).toNat < 2 ^ 64 := by simp; omega
  have nextOk := addChecked_of_lt nextBound
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have nextLe : slot + 1 ≤ last := UInt64.le_iff_toNat_le.mpr (by
    simp only [UInt64.toNat_one] at nextNat; omega)
  obtain ⟨startTime, startOk, startNat, _⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt beforeEnd) endOk
  obtain ⟨following, followingOk, _, followingLe⟩ :=
    exists_timeAtSlotMs_of_le nextLe endOk
  obtain ⟨beginTime', beginOk', _, beginLe⟩ := exists_timeAtSlotMs_of_le afterBegin startOk
  rw [beginOk, Except.ok.injEq] at beginOk'
  subst beginTime'
  obtain ⟨due, dueOk⟩ := fits.1
  have deadline : IsAttestationDeadline fork config genesisTimeMs slot
      (startTime.toNat + due.toNat) := ⟨startTime, due, startOk, dueOk, rfl⟩
  have beginLe := UInt64.le_iff_toNat_le.mp beginLe
  have followingLe := UInt64.le_iff_toNat_le.mp followingLe
  have firstLe : first ≤ startTime.toNat + due.toNat := by omega
  obtain ⟨n, attestation, indexed, vote, committees⟩ :=
    votes v honest slot committeeIndex _ afterBegin beforeEnd duty deadline
      (started.trans firstLe)
  exact ⟨slot + 1, startTime, following, _, n, attestation, indexed,
    nextOk, startOk, followingOk, deadline, firstLe,
    fits.before_boundary nextOk startOk followingOk deadline, by omega, vote, committees⟩

/-- An accepted attestation stores its target state and records the votes of its indexed form. -/
theorem Store.onAttestation_eq_of_reads {store after : Store preset fork}
    {attestation : Attestation preset fork} {isFromBlock : Bool}
    {indexed : IndexedAttestation preset fork}
    -- The store accepts the attestation, which gives the store `after`.
    (accepted : store.onAttestation config checks attestation isFromBlock = .ok after)
    -- The store reads the attestation as `indexed`, with a valid signature.
    (reads : ReadsAttestation config checks store attestation indexed) :
    -- Storing the target state gives a store `withTarget`, the one that the reads name.
    ∃ withTarget, store.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget ∧
      -- The store `after` is `withTarget` with the votes of the indexed validators recorded.
      after = withTarget.updateLatestMessages indexed.attestingIndices.data.toList attestation := by
  obtain ⟨withTarget, targetState, stored, found, indexedOk, signed⟩ := reads
  refine ⟨withTarget, stored, ?_⟩
  unfold Store.onAttestation at accepted
  cases valid : store.validateOnAttestation config attestation isFromBlock with
  | error err => simp [valid, bind, Except.bind] at accepted
  | ok value =>
    cases value
    simp only [valid, stored, found, indexedOk, signed, bind, Except.bind, Except.mapError,
      ↓reduceIte] at accepted
    cases committees : checkAttestationCommittees targetState attestation <;>
      simp_all [pure, Except.pure]

/-- An up-to-date store holds a vote for each non-equivocating signer of an accepted attestation. -/
theorem UpToDate.recorded {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset fork}
    -- The store is up to date at time `time`, with the view `view`.
    (upToDate : UpToDate config checks sources time view store)
    -- The attestation is in the view.
    {attestation : Attestation preset fork} (seen : .attestation attestation ∈ view)
    -- The store accepts the attestation, as one that no block carries.
    (accepted : store.onAttestation config checks attestation false = .ok after)
    {indexed : IndexedAttestation preset fork}
    -- The store reads the attestation as `indexed`, with a valid signature.
    (reads : ReadsAttestation config checks store attestation indexed) {v : ValidatorIndex}
    -- The validator `v` is an attesting index of `indexed`.
    (voter : v ∈ indexed.attestingIndices.data.toList)
    -- The store does not count `v` as an equivocator.
    (counted : v ∉ store.equivocatingIndices) :
    -- The store holds a latest vote `m` of `v`.
    ∃ m, store.latestMessages[v]? = some m ∧
      -- Its rank is at least the rank of the attestation's vote.
      (LatestMessage.ofAttestation attestation).rank ≤ m.rank := by
  have fixed : after = store := upToDate.2 after (.attestation seen accepted)
  obtain ⟨withTarget, -, result⟩ := Store.onAttestation_eq_of_reads accepted reads
  have counted' : v ∉ withTarget.equivocatingIndices := by
    simpa [← fixed, result, Store.updateLatestMessages] using counted
  have voted := Store.foldl_recordVote indexed.attestingIndices.data.toList
    withTarget.latestMessages voter counted' (message := LatestMessage.ofAttestation attestation)
  simpa [← fixed, result, Store.updateLatestMessages] using voted

/-- Under synchrony, an up-to-date honest receiver that accepts an honest vote records its voter. -/
theorem VoteAt.recorded {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ) {v u : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {committeeIndex : CommitteeIndex} {time n : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `time`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex time n attestation indexed) {k : ℕ}
    -- The time of event `k` is at least a delay after the time of the vote.
    (late : time + Δ ≤ (e.world k).time)
    -- The receiver's store at event `k` is up to date.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    {after : Store preset fork}
    -- The receiver's store accepts the attestation, which synchrony alone does not establish.
    (accepted : ((e.world k).state u).onAttestation config checks attestation false = .ok after)
    -- The receiver's store reads the attestation as `indexed`, with a valid signature.
    (reads : ReadsAttestation config checks ((e.world k).state u) attestation indexed)
    -- The receiver's store does not count the voter as an equivocator.
    (counted : v ∉ ((e.world k).state u).equivocatingIndices) :
    -- The receiver's store at event `k` holds a latest vote `m` of the voter.
    ∃ m, ((e.world k).state u).latestMessages[v]? = some m ∧
      -- Its rank is at least the rank of the honest vote.
      (LatestMessage.ofAttestation attestation).rank ≤ m.rank := by
  have seen := e.mem_view_of_send sync vote.sends honest receiver
    (by simpa [vote.atTime] using late)
  exact upToDate.recorded seen accepted reads (by simp [vote.alone]) counted

/-- A receiver that records an honest vote retains a vote of at least that rank at later events. -/
theorem VoteAt.recorded_of_le {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ) {v u : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {committeeIndex : CommitteeIndex}
    {time n : ℕ} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `time`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex time n attestation indexed) {k : ℕ}
    -- The time of event `k` is at least a delay after the time of the vote.
    (late : time + Δ ≤ (e.world k).time)
    -- The receiver's store at event `k` is up to date.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    {after : Store preset fork}
    -- The receiver's store at event `k` accepts the attestation, as one that no block carries.
    (accepted : ((e.world k).state u).onAttestation config checks attestation false = .ok after)
    -- The receiver's store at event `k` reads the attestation as `indexed`, with a valid signature.
    (reads : ReadsAttestation config checks ((e.world k).state u) attestation indexed)
    -- The receiver's store at event `k` does not count the voter as an equivocator.
    (counted : v ∉ ((e.world k).state u).equivocatingIndices) {later : ℕ}
    -- Event `later` is at or after event `k`.
    (le : k ≤ later) :
    -- The receiver's store at event `later` holds a latest vote `m` of the voter.
    ∃ m, ((e.world later).state u).latestMessages[v]? = some m ∧
      -- Its rank is at least the rank of the honest vote.
      (LatestMessage.ofAttestation attestation).rank ≤ m.rank := by
  obtain ⟨m, found, rank⟩ := vote.recorded sync honest receiver late upToDate accepted reads counted
  obtain ⟨last, kept, grew⟩ := Execution.latestMessages_rank e le found
  exact ⟨last, kept, UInt64.le_trans rank grew⟩

/-- A duty's epoch is current or previous at the next slot. -/
private theorem epoch_recent_at_next_slot {slot next : Slot}
    (nextOk : addChecked slot 1 = .ok next) :
    computeEpochAtSlot preset slot = computeEpochAtSlot preset next ∨
      computeEpochAtSlot preset slot = saturatingSub (computeEpochAtSlot preset next) 1 := by
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at nextNat
  have quotient : (slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat +
        if preset.SLOTS_PER_EPOCH.toNat ∣ slot.toNat + 1 then 1 else 0 := Nat.succ_div
  by_cases same : computeEpochAtSlot preset slot = computeEpochAtSlot preset next
  · exact Or.inl same
  · right
    have different : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≠
        next.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      intro eq
      exact same (UInt64.toNat_inj.mp (by simpa [computeEpochAtSlot] using eq))
    have step : next.toNat / preset.SLOTS_PER_EPOCH.toNat =
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
      rw [nextNat]
      rw [nextNat] at different
      split at quotient <;> omega
    apply UInt64.toNat_inj.mp
    simp only [computeEpochAtSlot, saturatingSub]
    by_cases h : (1 : UInt64) < next / preset.SLOTS_PER_EPOCH
    · simp only [h, ite_true]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
      simp only [UInt64.toNat_div, UInt64.toNat_one]
      rw [step]
      exact (Nat.add_sub_cancel _ _).symm
    · simp only [h, ite_false, UInt64.toNat_zero, UInt64.toNat_div]
      have : (next / preset.SLOTS_PER_EPOCH).toNat ≤ 1 := by
        simpa only [UInt64.lt_iff_toNat_lt, UInt64.toNat_one, not_lt] using h
      simp only [UInt64.toNat_div] at this
      rw [step] at this
      exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right this)

open EthLib.Consensus.Store in
/-- After the block, epoch and payload checks, a wire vote must wait for the next slot. -/
theorem validateOnAttestation_eq_of_facts {store : Store preset fork}
    {attestation : Attestation preset fork} {target voted : BeaconBlock preset fork}
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The target epoch is the current epoch or the one before it.
    (recent : attestation.data.target.epoch = computeEpochAtSlot preset current ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset current) 1)
    -- The target epoch is the epoch of the vote's slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The store holds the target block `target`.
    (targetKnown : store.blocks[attestation.data.target.root]? = some target)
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
  have targetOk := block_ok_iff.mpr targetKnown
  have votedOk := block_ok_iff.mpr votedKnown
  have notEarlier := UInt64.not_lt.mpr notFuture
  unfold validateOnAttestation
  by_cases gloas : .glamsterdam ≤ fork <;> by_cases past : attestation.data.slot < current <;>
    simp [gloas, recentOk, targetOk, votedOk, notEarlier, payload,
      ← epoch, checkpoint, dueOk, currentOk, dueBound, past, bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Except.mapError, discard, Functor.mapConst, Except.map]

/-- A store that can compute the state of a target can store it and read it back. -/
theorem Store.exists_storeTargetCheckpointState {store : Store preset fork}
    {target : Checkpoint} {state : BeaconState preset fork}
    (computed : store.computeCheckpointState config checks target = .ok state) :
    ∃ withTarget targetState,
      store.storeTargetCheckpointState config checks target = .ok withTarget ∧
      withTarget.checkpointState target = .ok targetState := by
  by_cases cached : store.checkpointStates.contains target
  · have member := Std.TreeMap.contains_iff_mem.mp cached
    have present := Std.TreeMap.mem_iff_isSome_getElem?.mp member
    obtain ⟨targetState, found⟩ := Option.isSome_iff_exists.mp present
    refine ⟨store, targetState, ?_, EthLib.Consensus.Store.checkpointState_ok_iff.mpr found⟩
    simp [EthLib.Consensus.Store.storeTargetCheckpointState, cached, pure, Except.pure]
  · refine ⟨{ store with checkpointStates := store.checkpointStates.insert target state },
      state, ?_, EthLib.Consensus.Store.checkpointState_ok_iff.mpr (by simp)⟩
    simp [EthLib.Consensus.Store.storeTargetCheckpointState, cached, computed, bind, Except.bind,
      pure, Except.pure]

/-- A held, timely duty attestation is accepted, or bounded honest stores name a collision. -/
theorem VoteAt.accepted_of_target_known {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {slot : Slot} {committeeIndex : CommitteeIndex} {deadline n k : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex deadline n attestation indexed)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : ∀ withTarget targetState,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    -- The time of event `n` is at most `last`.
    (nBound : (e.world n).time ≤ last)
    -- The time of event `k` is at most `last`.
    (kBound : (e.world k).time ≤ last)
    {targetBlock : BeaconBlock preset fork}
    -- The receiver's store at event `k` holds the target block.
    (known : ((e.world k).state w).blocks[attestation.data.target.root]? = some targetBlock)
    -- That store passes the checks of an attestation that no block carries.
    (valid : ((e.world k).state w).validateOnAttestation config attestation false = .ok ()) :
    -- The receiver's store at event `k` accepts the attestation.
    ((∃ after, ((e.world k).state w).onAttestation config checks attestation false = .ok after) ∧
      -- That store reads the attestation as `indexed`, with a valid signature.
      ReadsAttestation config checks ((e.world k).state w) attestation indexed) ∨
    -- Otherwise the stores of two honest validators, at some events `n` and `m`, collide.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m,
      -- The time of event `n` is at most `last`.
      (e.world n).time ≤ last ∧
      -- The time of event `m` is at most `last`.
      (e.world m).time ≤ last ∧
      -- The two stores hold different blocks at one root.
      ∃ root collision, EthLib.Consensus.Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  rcases EthLib.Consensus.Store.blocks_agree_or_collision
      (fun i : ValidatorIndex × ℕ => (e.world i.2).state i.1)
      (fun i => i.1 ∈ J ∧ (e.world i.2).time ≤ last) with agree | collision
  swap
  · obtain ⟨⟨u, n⟩, ⟨hu, hn⟩, ⟨v, m⟩, ⟨hv, hm⟩, root, collision, found⟩ := collision
    exact .inr ⟨u, hu, v, hv, n, m, hn, hm, root, collision, found⟩
  obtain ⟨sourceStore, sourceState, sourceStored, sourceRead, indexedOk, signed⟩ := vote.reads
  obtain ⟨base, boundary, baseFound, boundaryOk, ran⟩ :=
    e.targetState_fixedChecks anchored start honest sourceStored sourceRead
  have reached := e.reachable
    (fun u hu => (start u hu).symm ▸ EthLib.Consensus.Store.Reachable.anchor anchored) k w receiver
  obtain ⟨receiverBase, receiverBaseFound, _, _⟩ := reached.blockStatesFromParents known
  have baseEq := e.blockStates_eq anchored (start v honest) (start w receiver)
    (agree (v, n) ⟨honest, nBound⟩ (w, k) ⟨receiver, kBound⟩) baseFound receiverBaseFound
  subst receiverBase
  have computed : ((e.world k).state w).computeCheckpointState config checks
      attestation.data.target = .ok sourceState := by
    simpa [EthLib.Consensus.Store.computeCheckpointState, EthLib.Consensus.Store.blockStateAtEpoch,
      EthLib.Consensus.Store.blockState_ok_iff.mpr receiverBaseFound,
      boundaryOk, lookaheadState, bind, Except.bind, Except.mapError] using ran
  obtain ⟨withTarget, targetState, stored, read⟩ := Store.exists_storeTargetCheckpointState computed
  rcases e.targetStates_eq_or_collision anchored start honest receiver nBound
      kBound sourceStored sourceRead stored read with stateEq | collision
  swap
  · exact .inr collision
  subst targetState
  have committees := committees sourceStore sourceState sourceStored sourceRead
  left
  refine ⟨⟨withTarget.updateLatestMessages indexed.attestingIndices.data.toList attestation, ?_⟩,
    ⟨withTarget, sourceState, stored, read, indexedOk, signed⟩⟩
  simp [EthLib.Consensus.Store.onAttestation, valid, stored, read, committees, indexedOk, signed,
    bind, Except.bind, Except.mapError, pure, Except.pure]

/-- At every fork, a receiver in the recency window accepts a held duty vote, or stores collide. -/
theorem VoteAt.accepted_at_slot_of_payloadVote {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {slot current : Slot} {committeeIndex : CommitteeIndex} {deadline n arrival : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex deadline n attestation indexed)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : ∀ withTarget targetState,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    -- The current slot of the receiver's store at event `arrival` is `current`.
    (currentOk : ((e.world arrival).state w).getCurrentSlot config = .ok current)
    -- The vote's target epoch is the receiver's current epoch or the one before it.
    (recent : attestation.data.target.epoch = computeEpochAtSlot preset current ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset current) 1)
    -- The vote's slot is before the receiver's current slot.
    (past : attestation.data.slot < current)
    -- The time of event `arrival` is at most `last`.
    (arrivalBound : (e.world arrival).time ≤ last)
    -- The time of event `n` is at most `last`.
    (nBound : (e.world n).time ≤ last)
    {voted : BeaconBlock preset fork}
    -- The receiver's store at event `arrival` holds the voted block `voted`.
    (votedKnown : ((e.world arrival).state w).blocks[attestation.data.beaconBlockRoot]? =
      some voted)
    -- The voted block is at or before the vote's slot.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- From Gloas, the receiver's store accepts the payload status that the vote names.
    (payload : ∀ gloas : .glamsterdam ≤ fork,
      ((e.world arrival).state w).validatePayloadVote gloas attestation voted = .ok ())
    -- In that store, the voted block's checkpoint at the target epoch is the target root.
    (checkpoint : ((e.world arrival).state w).getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    -- The receiver's store at event `arrival` accepts the attestation.
    ((∃ after, ((e.world arrival).state w).onAttestation config checks attestation false =
        .ok after) ∧
      -- That store reads the attestation as `indexed`, with a valid signature.
      ReadsAttestation config checks ((e.world arrival).state w) attestation indexed) ∨
    -- Otherwise two honest stores collide, at events with times at most `last`.
    HonestCollision (e := e) last := by
  obtain ⟨_, target, _, targetKnown, _, _⟩ :=
    EthLib.Consensus.Store.isAncestor_of_getCheckpointBlock checkpoint
  -- The honest vote's data puts its target at the epoch of its slot.
  have epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := vote.honestData
    exact target_epoch_eq_of_getAttestationData made
  have fits : attestation.data.slot.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (UInt64.lt_iff_toNat_lt.mp past) current.toNat_lt
  have valid := validateOnAttestation_eq_of_facts currentOk recent epoch targetKnown votedKnown
    notFuture payload checkpoint fits
  rw [ite_eq_left past] at valid
  exact vote.accepted_of_target_known anchored start honest receiver committees
    nBound arrivalBound targetKnown valid

/-- At every fork, a held duty vote is accepted at the next slot, or honest stores collide. -/
theorem VoteAt.accepted_at_next_slot_of_payloadVote {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {slot next : Slot} {committeeIndex : CommitteeIndex} {deadline n arrival : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex deadline n attestation indexed)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : ∀ withTarget targetState,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    -- The vote is for the duty slot.
    (dataSlot : attestation.data.slot = slot)
    -- The slot `next` follows the duty slot, without overflow.
    (nextOk : addChecked slot 1 = .ok next)
    -- The current slot of the receiver's store at event `arrival` is `next`.
    (currentOk : ((e.world arrival).state w).getCurrentSlot config = .ok next)
    -- The time of event `arrival` is at most `last`.
    (arrivalBound : (e.world arrival).time ≤ last)
    -- The time of event `n` is at most `last`.
    (nBound : (e.world n).time ≤ last)
    {voted : BeaconBlock preset fork}
    -- The receiver's store at event `arrival` holds the voted block `voted`.
    (votedKnown : ((e.world arrival).state w).blocks[attestation.data.beaconBlockRoot]? =
      some voted)
    -- The voted block is at or before the duty slot.
    (notFuture : voted.slot ≤ slot)
    -- From Gloas, the receiver's store accepts the payload status that the vote names.
    (payload : ∀ gloas : .glamsterdam ≤ fork,
      ((e.world arrival).state w).validatePayloadVote gloas attestation voted = .ok ())
    -- In that store, the voted block's checkpoint at the target epoch is the target root.
    (checkpoint : ((e.world arrival).state w).getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    -- The receiver's store at event `arrival` accepts the attestation.
    ((∃ after, ((e.world arrival).state w).onAttestation config checks attestation false =
        .ok after) ∧
      -- That store reads the attestation as `indexed`, with a valid signature.
      ReadsAttestation config checks ((e.world arrival).state w) attestation indexed) ∨
    -- Otherwise two honest stores collide, at events with times at most `last`.
    HonestCollision (e := e) last := by
  -- The honest vote's data puts its target at the epoch of its slot.
  have epoch : attestation.data.target.epoch = computeEpochAtSlot preset slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := vote.honestData
    exact dataSlot ▸ target_epoch_eq_of_getAttestationData made
  have past : attestation.data.slot < next := UInt64.lt_iff_toNat_lt.mpr (by
    have sum := (addChecked_ok_iff.mp (dataSlot ▸ nextOk)).2
    simp only [UInt64.toNat_one] at sum
    omega)
  exact vote.accepted_at_slot_of_payloadVote anchored start honest receiver committees currentOk
    ((epoch.trans (congrArg (computeEpochAtSlot preset) dataSlot).symm) ▸
      epoch_recent_at_next_slot (dataSlot ▸ nextOk))
    past arrivalBound nBound votedKnown (dataSlot ▸ notFuture) payload checkpoint

/-- From Gloas, a receiver passes the payload check of a held honest vote, or stores collide. -/
theorem VoteAt.validatePayloadVote_or_collision {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    -- The voter's store starts as the anchor store.
    (startVoter : e.start v = anchor)
    -- The receiver's store starts as the anchor store.
    (startReceiver : e.start w = anchor)
    {slot : Slot} {committeeIndex : CommitteeIndex} {deadline n arrival : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex deadline n attestation indexed)
    -- The time of event `arrival` is at least a delay after the deadline.
    (late : deadline + Δ ≤ (e.world arrival).time)
    -- The time of event `arrival` is at most `last`.
    (arrivalBound : (e.world arrival).time ≤ last)
    -- Each envelope in its view that the receiver's store accepts has its root marked verified.
    (closed : ∀ (signed : SignedExecutionPayloadEnvelope preset fork) after,
      .envelope gloas signed ∈ (e.world arrival).view w →
      ((e.world arrival).state w).onExecutionPayloadEnvelope config checks sources gloas signed =
        .ok after →
      ((e.world arrival).state w).isPayloadVerified gloas signed.message.beaconBlockRoot = true)
    {voted : BeaconBlock preset fork}
    -- The receiver's store at event `arrival` holds the voted block `voted`.
    (votedKnown : ((e.world arrival).state w).blocks[attestation.data.beaconBlockRoot]? =
      some voted) :
    -- That store accepts the payload status that the vote names.
    ((e.world arrival).state w).validatePayloadVote gloas attestation voted = .ok () ∨
      -- Otherwise two honest stores collide, at events with times at most `last`.
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  -- The voter's head is the voted block, since the two stores agree.
  obtain ⟨head, headBlock, -, state, headOk, headKnown, -, -, made⟩ := vote.honestData
  obtain ⟨indexOk, -, slotEq, rootEq, -, -⟩ := getAttestationData_eq_ok_iff.mp made
  have nBound : (e.world n).time ≤ last := by
    have := vote.atTime
    omega
  obtain rfl : headBlock = voted := agree v honest w receiver n arrival nBound arrivalBound _ _ _
    (by rw [rootEq]; exact headKnown) votedKnown
  -- A vote at its head's slot or on an empty head names no payload.
  by_cases same : headBlock.slot = state.slot
  · rw [attestationDataIndex_of_glamsterdam_of_eq gloas same, Except.ok.injEq] at indexOk
    exact .inl (by simp [Store.validatePayloadVote, ← indexOk, pure, Except.pure])
  rw [attestationDataIndex_of_glamsterdam_of_ne gloas same] at indexOk
  cases status : head.payloadStatus <;> rw [status] at indexOk <;>
    simp only [Except.ok.injEq, reduceCtorEq] at indexOk
  · exact .inl (by simp [Store.validatePayloadVote, ← indexOk, pure, Except.pure])
  -- A full head has its payload verified at the voter, and synchrony delivers it.
  have verified := Store.isPayloadVerified_of_getHead gloas headOk status
  rw [← rootEq] at verified
  obtain ⟨st, stFound, -⟩ :=
    Store.Reachable.blockStatesFromParents
      (e.reachable_of_start (startReceiver ▸ Store.Reachable.anchor anchored) arrival) votedKnown
  rcases e.payloadVerified_of_partiallySynchronous sync gloas anchored honest receiver
      startVoter startReceiver (by rw [vote.atTime, Nat.max_zero]; exact late) arrivalBound
      closed verified ⟨st, stFound⟩ with delivered | collision
  · have slotNe : headBlock.slot ≠ attestation.data.slot := slotEq ▸ same
    exact .inl (by simp [Store.validatePayloadVote, ← indexOk, slotNe, delivered, pure,
      Except.pure])
  · exact .inr collision

/-- A held duty vote is accepted at the next slot, or bounded honest stores name a collision. -/
theorem VoteAt.accepted_at_next_slot
    -- The fork is before Gloas.
    (preGloas : fork < .glamsterdam) {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {slot next : Slot} {committeeIndex : CommitteeIndex} {deadline n arrival : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex deadline n attestation indexed)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : ∀ withTarget targetState,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    -- The vote is for the duty slot.
    (dataSlot : attestation.data.slot = slot)
    -- The slot `next` follows the duty slot, without overflow.
    (nextOk : addChecked slot 1 = .ok next)
    -- The current slot of the receiver's store at event `arrival` is `next`.
    (currentOk : ((e.world arrival).state w).getCurrentSlot config = .ok next)
    -- The time of event `arrival` is at most `last`.
    (arrivalBound : (e.world arrival).time ≤ last)
    -- The time of event `n` is at most `last`.
    (nBound : (e.world n).time ≤ last)
    {voted : BeaconBlock preset fork}
    -- The receiver's store at event `arrival` holds the voted block `voted`.
    (votedKnown : ((e.world arrival).state w).blocks[attestation.data.beaconBlockRoot]? =
      some voted)
    -- The voted block is at or before the duty slot.
    (notFuture : voted.slot ≤ slot)
    -- In that store, the voted block's checkpoint at the target epoch is the target root.
    (checkpoint : ((e.world arrival).state w).getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    -- The receiver's store at event `arrival` accepts the attestation.
    ((∃ after, ((e.world arrival).state w).onAttestation config checks attestation false =
        .ok after) ∧
      -- That store reads the attestation as `indexed`, with a valid signature.
      ReadsAttestation config checks ((e.world arrival).state w) attestation indexed) ∨
    -- Otherwise the stores of two honest validators, at some events `n` and `m`, collide.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m,
      -- The time of event `n` is at most `last`.
      (e.world n).time ≤ last ∧
      -- The time of event `m` is at most `last`.
      (e.world m).time ≤ last ∧
      -- The two stores hold different blocks at one root.
      ∃ root collision, EthLib.Consensus.Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  exact vote.accepted_at_next_slot_of_payloadVote anchored start honest receiver committees
    dataSlot nextOk currentOk arrivalBound nBound votedKnown notFuture
    (fun gloas => False.elim (Nat.not_le_of_lt preGloas gloas)) checkpoint

/-- A delivered duty is recorded and retained in the recency window, or honest stores collide. -/
theorem VoteAt.recorded_at_slot {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {slot current : Slot} {committeeIndex : CommitteeIndex} {deadline n arrival endpoint : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex deadline n attestation indexed)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : ∀ withTarget targetState,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    -- The current slot of the receiver's store at event `arrival` is `current`.
    (currentOk : ((e.world arrival).state w).getCurrentSlot config = .ok current)
    -- The vote's target epoch is the receiver's current epoch or the one before it.
    (recent : attestation.data.target.epoch = computeEpochAtSlot preset current ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset current) 1)
    -- The vote's slot is before the receiver's current slot.
    (past : attestation.data.slot < current)
    -- The time of event `arrival` is at least a delay after the deadline.
    (late : deadline + Δ ≤ (e.world arrival).time)
    -- The receiver's store at event `arrival` is up to date.
    (upToDate : UpToDate config checks sources (e.world arrival).time
      ((e.world arrival).view w) ((e.world arrival).state w))
    -- That store does not count the voter as an equivocator.
    (counted : v ∉ ((e.world arrival).state w).equivocatingIndices)
    -- Event `endpoint` is at or after event `arrival`.
    (later : arrival ≤ endpoint)
    -- The time of event `arrival` is at most `last`.
    (arrivalBound : (e.world arrival).time ≤ last)
    {voted : BeaconBlock preset fork}
    -- The receiver's store at event `arrival` holds the voted block `voted`.
    (votedKnown : ((e.world arrival).state w).blocks[attestation.data.beaconBlockRoot]? =
      some voted)
    -- The voted block is at or before the vote's slot.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- In that store, the voted block's checkpoint at the target epoch is the target root.
    (checkpoint : ((e.world arrival).state w).getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    -- The receiver's store at event `endpoint` holds a latest vote `message` of the voter.
    (∃ message, ((e.world endpoint).state w).latestMessages[v]? = some message ∧
      -- Its rank is at least the rank of the duty vote.
      (LatestMessage.ofAttestation attestation).rank ≤ message.rank) ∨
    -- Otherwise the stores of two honest validators, at some events `n` and `m`, collide.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m,
      -- The time of event `n` is at most `last`.
      (e.world n).time ≤ last ∧
      -- The time of event `m` is at most `last`.
      (e.world m).time ≤ last ∧
      -- The two stores hold different blocks at one root.
      ∃ root collision, EthLib.Consensus.Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  have nBound : (e.world n).time ≤ last := by have := vote.atTime; omega
  -- From Gloas the payload check of the vote passes, as the receiver is a fixed point.
  have accepted : ((∃ after, ((e.world arrival).state w).onAttestation config checks attestation
        false = .ok after) ∧
      ReadsAttestation config checks ((e.world arrival).state w) attestation indexed) ∨
      HonestCollision (e := e) last := by
    by_cases gloas : .glamsterdam ≤ fork
    · rcases vote.validatePayloadVote_or_collision sync gloas anchored honest
          receiver (start v honest) (start w receiver) late arrivalBound
          (fun _ _ mem accepted => upToDate.2 _ (.envelope mem accepted) ▸
            Store.onExecutionPayloadEnvelope_verified accepted) votedKnown with checked | collision
      · exact vote.accepted_at_slot_of_payloadVote anchored start honest receiver committees
          currentOk recent past arrivalBound nBound votedKnown notFuture (fun _ => checked)
          checkpoint
      · exact .inr collision
    · exact vote.accepted_at_slot_of_payloadVote anchored start honest receiver committees
        currentOk recent past arrivalBound nBound votedKnown notFuture (fun g => absurd g gloas)
        checkpoint
  rcases accepted with ⟨⟨after, accepted⟩, reads⟩ | collision
  swap
  · exact .inr collision
  exact .inl (vote.recorded_of_le sync honest receiver late upToDate accepted reads counted later)

/-- A delivered duty is recorded and retained, or bounded honest stores name a collision. -/
theorem VoteAt.recorded_at_next_slot {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {slot next : Slot} {committeeIndex : CommitteeIndex} {deadline n arrival endpoint : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committeeIndex deadline n attestation indexed)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : ∀ withTarget targetState,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    -- The vote is for the duty slot.
    (dataSlot : attestation.data.slot = slot)
    -- The slot `next` follows the duty slot, without overflow.
    (nextOk : addChecked slot 1 = .ok next)
    -- The current slot of the receiver's store at event `arrival` is `next`.
    (currentOk : ((e.world arrival).state w).getCurrentSlot config = .ok next)
    -- The time of event `arrival` is at least a delay after the deadline.
    (late : deadline + Δ ≤ (e.world arrival).time)
    -- The receiver's store at event `arrival` is up to date.
    (upToDate : UpToDate config checks sources (e.world arrival).time
      ((e.world arrival).view w) ((e.world arrival).state w))
    -- That store does not count the voter as an equivocator.
    (counted : v ∉ ((e.world arrival).state w).equivocatingIndices)
    -- Event `endpoint` is at or after event `arrival`.
    (later : arrival ≤ endpoint)
    -- The time of event `arrival` is at most `last`.
    (arrivalBound : (e.world arrival).time ≤ last)
    {voted : BeaconBlock preset fork}
    -- The receiver's store at event `arrival` holds the voted block `voted`.
    (votedKnown : ((e.world arrival).state w).blocks[attestation.data.beaconBlockRoot]? =
      some voted)
    -- The voted block is at or before the duty slot.
    (notFuture : voted.slot ≤ slot)
    -- In that store, the voted block's checkpoint at the target epoch is the target root.
    (checkpoint : ((e.world arrival).state w).getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    -- The receiver's store at event `endpoint` holds a latest vote `message` of the voter.
    (∃ message, ((e.world endpoint).state w).latestMessages[v]? = some message ∧
      -- Its rank is at least the rank of the duty vote.
      (LatestMessage.ofAttestation attestation).rank ≤ message.rank) ∨
    -- Otherwise the stores of two honest validators, at some events `n` and `m`, collide.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m,
      -- The time of event `n` is at most `last`.
      (e.world n).time ≤ last ∧
      -- The time of event `m` is at most `last`.
      (e.world m).time ≤ last ∧
      -- The two stores hold different blocks at one root.
      ∃ root collision, EthLib.Consensus.Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  have epoch : attestation.data.target.epoch = computeEpochAtSlot preset slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := vote.honestData
    exact dataSlot ▸ target_epoch_eq_of_getAttestationData made
  have past : attestation.data.slot < next := UInt64.lt_iff_toNat_lt.mpr (by
    have sum := (addChecked_ok_iff.mp (dataSlot ▸ nextOk)).2
    simp only [UInt64.toNat_one] at sum
    omega)
  exact vote.recorded_at_slot sync anchored start honest receiver committees currentOk
    ((epoch.trans (congrArg (computeEpochAtSlot preset) dataSlot).symm) ▸
      epoch_recent_at_next_slot (dataSlot ▸ nextOk))
    past late upToDate counted later arrivalBound votedKnown (dataSlot ▸ notFuture) checkpoint

/-- Honest signatures for one target epoch carry the same attestation data. -/
theorem Execution.data_eq_of_signed_of_target_epoch (slots : 0 < config.SLOT_DURATION_MS)
    {n k : ℕ} {first second : Message preset fork} (sentFirst : first ∈ (e.world n).sent)
    (sentSecond : second ∈ (e.world k).sent) {v : ValidatorIndex} {data other : AttestationData}
    (signedFirst : (v, data) ∈ statements config checks anchorState anchorBlock first)
    (signedSecond : (v, other) ∈ statements config checks anchorState anchorBlock second)
    (honest : v ∈ J) (epoch : data.target.epoch = other.target.epoch) : data = other := by
  have nonslashable := e.isSlashableAttestationData_honest slots (max n k) honest
    (e.monotone_sent (Nat.le_max_left n k) sentFirst)
    (e.monotone_sent (Nat.le_max_right n k) sentSecond) signedFirst signedSecond
  by_contra different
  simp [isSlashableAttestationData, different, epoch] at nonslashable

/-- A latest vote at or above a signed vote's rank cannot come from an older slot. -/
theorem Execution.latest_slot_floor_of_signed_rank
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The fork is before Gloas.
    (preGloas : fork < .glamsterdam)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {n k : ℕ}
    {message other : Message preset fork}
    -- The message `message` is among those sent before event `n`.
    (sent : message ∈ (e.world n).sent)
    -- The message `other` is among those sent before event `k`.
    (sentOther : other ∈ (e.world k).sent)
    {data : AttestationData} {attestation : Attestation preset fork}
    -- In `message`, the validator `v` signs the data `data`.
    (signed : (v, data) ∈ statements config checks anchorState anchorBlock message)
    -- In `other`, the validator `v` signs the data of `attestation`.
    (signedOther : (v, attestation.data) ∈
      statements config checks anchorState anchorBlock other)
    -- The store `store` holds the facts behind a latest vote of `v` from `attestation`.
    {store : Store preset fork} (origin : store.VoteOrigin config v attestation)
    -- The target epoch of `data` is the epoch of its slot.
    (epoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The rank of the vote of `attestation` is at least the target epoch of `data`.
    (rank : (LatestMessage.ofAttestation (fork := fork) attestation).rank ≥ data.target.epoch)
    -- The slot `slot` is at most the slot of `data`.
    {slot : Slot} (floor : slot ≤ data.slot) :
    -- The slot `slot` is at most the slot of `attestation`.
    slot ≤ attestation.data.slot := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt preGloas
  have targetLe : data.target.epoch ≤ attestation.data.target.epoch := by
    simpa [LatestMessage.rank, LatestMessage.ofAttestation, notGloas] using rank
  by_cases same : data.target.epoch = attestation.data.target.epoch
  · have dataEq := Execution.data_eq_of_signed_of_target_epoch slots sent sentOther
      signed signedOther honest same
    exact dataEq ▸ floor
  · have targetLt := UInt64.lt_of_le_of_ne targetLe same
    have slotLe : data.slot ≤ attestation.data.slot := by
      by_contra h
      have reversed := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
        (UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt (UInt64.not_le.mp h)))
      rw [epoch, origin.targetEpoch] at targetLt
      have strict := UInt64.lt_iff_toNat_lt.mp targetLt
      simp only [computeEpochAtSlot, UInt64.toNat_div] at strict
      omega
    exact UInt64.le_trans floor slotLe

/-- An honest duty vote is a sent message that signs its own data. -/
theorem VoteAt.signed_sent {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor) {v : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committee deadline n attestation indexed) :
    -- The attestation is among the messages sent before event `n + 1`.
    Message.attestation attestation ∈ (e.world (n + 1)).sent ∧
      -- In it, the voter signs the data of the attestation.
      (v, attestation.data) ∈
        statements config checks anchorState anchorBlock (Message.attestation attestation) := by
  refine ⟨e.view_subset_sent (n + 1) v (by simp [Execution.world_succ, vote.sends, World.apply]),
    ?_⟩
  obtain ⟨_, _, _, _, indexedOk, _⟩ := vote.reads
  obtain ⟨attesters, attestersOk, _⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  obtain ⟨indexed', indexedOk', _, dataEq, _⟩ :=
    getIndexedAttestation_of_getAttestingIndices attestersOk
  rw [indexedOk, Except.ok.injEq] at indexedOk'
  subst indexedOk'
  have reached := e.reachable
    (fun u hu => (start u hu) ▸ Store.Reachable.anchor anchored) n v honest
  refine ⟨(e.world n).state v, indexed, reached, vote.reads, ?_, dataEq.symm⟩
  have alone := vote.alone
  simp only [← Array.mem_toList_iff, alone, List.mem_singleton]

/-- A latest vote ranked at least as high as an honest duty vote is from the duty slot or later. -/
theorem VoteAt.slot_le_of_latest_rank
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {v w : ValidatorIndex}
    -- The voter `v` is honest.
    (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, the voter sends `attestation` as its vote for the duty.
    (vote : VoteAt e v slot committee deadline n attestation indexed)
    -- The vote is for the duty slot.
    (dataSlot : attestation.data.slot = slot)
    -- Its target epoch is the epoch of the duty slot.
    (dataEpoch : attestation.data.target.epoch = computeEpochAtSlot preset slot) {k : ℕ}
    {message : LatestMessage fork}
    -- The receiver's store at event `k` holds the latest vote `message` of the voter.
    (latest : ((e.world k).state w).latestMessages[v]? = some message)
    -- Its rank is at least the rank of the duty vote.
    (rank : (LatestMessage.ofAttestation attestation).rank ≤ message.rank)
    {other : Attestation preset fork} {signedIn : Message preset fork}
    -- The message `signedIn` is in the receiver's view at event `k`.
    (seen : signedIn ∈ (e.world k).view w)
    -- In `signedIn`, the voter signs the data of the attestation `other`.
    (signed : (v, other.data) ∈ statements config checks anchorState anchorBlock signedIn)
    -- The latest vote is the vote of `other`.
    (latestEq : message = LatestMessage.ofAttestation other) :
    -- The duty slot is at most the slot of `other`.
    slot ≤ other.data.slot := by
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the latest vote ranks by its slot, at least the duty slot.
    rw [latestEq, LatestMessage.ofAttestation_rank_of_gloas gloas,
      LatestMessage.ofAttestation_rank_of_gloas gloas, dataSlot] at rank
    exact rank
  have preGloas : fork < .glamsterdam := Nat.lt_of_not_le gloas
  rw [LatestMessage.ofAttestation_rank_of_lt preGloas] at rank
  obtain ⟨origin, originIn, originSeen, originEq, originSigned, originVote⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver latest
  -- The two signed votes share the target epoch of the latest vote, so they carry one data.
  have sameData := Execution.data_eq_of_signed_of_target_epoch slots
    (e.view_subset_sent k w originSeen) (e.view_subset_sent k w seen) originSigned signed
    honest (by
      have both := originEq.symm.trans latestEq
      have ranks := congrArg LatestMessage.rank both
      rw [LatestMessage.ofAttestation_rank_of_lt preGloas,
        LatestMessage.ofAttestation_rank_of_lt preGloas] at ranks
      exact ranks)
  -- The duty vote is a sent message that signs its own data.
  obtain ⟨dutySent, dutySigned⟩ := vote.signed_sent anchored start honest
  have floor := Execution.latest_slot_floor_of_signed_rank slots preGloas honest dutySent
    (e.view_subset_sent k w originSeen) dutySigned originSigned originVote
    (by rw [dataEpoch, dataSlot]) (by rw [← originEq]; exact rank)
    (UInt64.le_of_eq dataSlot.symm)
  rwa [sameData] at floor

/-- After receipt the latest vote carries the same data or comes from a later duty. -/
theorem VoteAt.latest_after_receipt {anchor : Store preset fork}
    -- The anchor state and block give the anchor store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- All honest validators start there.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The receiver is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {slot nowSlot : Slot} {time n : ℕ}
    -- The receiver reads its current slot at the endpoint.
    (now : ((e.world n).state v).getCurrentSlot config = .ok nowSlot)
    -- The endpoint is within the collision bound.
    (bounded : (e.world n).time ≤ time)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The slot after the vote is `receipt`.
    {receipt : Slot} (receiptOk : Uint64.addChecked slot 1 = .ok receipt)
    -- Event `j` is no later than the endpoint.
    {j : ℕ} (later : j ≤ n)
    -- The receiver is in the slot after the vote at that event.
    (current : ((e.world j).state v).getCurrentSlot config = .ok receipt)
    -- Its store is up to date.
    (ready : UpToDate config checks sources (e.world j).time ((e.world j).view v)
      ((e.world j).state v))
    -- The execution is synchronous with delay Δ.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- The delay fits between the attestation deadline and the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores have no block collision through the endpoint time.
    (agree : ¬ HonestCollision (e := e) time)
    -- The duty slot has this attestation deadline.
    {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs slot d)
    -- The voter is honest.
    {w : ValidatorIndex} (hwJ : w ∈ J) {c : CommitteeIndex} {k : ℕ}
    {a : Attestation preset fork} {i : IndexedAttestation preset fork}
    -- The voter sends this attestation at that deadline.
    (vote : VoteAt e w slot c d k a i)
    -- The vote passes the committee check in its target state.
    (committees : VoteCommittees (config := config) (checks := checks) ((e.world k).state w) a)
    {block : BeaconBlock preset fork}
    -- The receiver holds the voted block at receipt.
    (held : ((e.world j).state v).blocks[a.data.beaconBlockRoot]? = some block)
    -- The voted block is no later than the duty slot.
    (notFuture : block.slot ≤ slot)
    -- The receiver reads the vote's target checkpoint on its block at receipt.
    (checkpoint : ((e.world j).state v).getCheckpointBlock a.data.beaconBlockRoot
      a.data.target.epoch = .ok a.data.target.root) :
    -- The attestation names the duty slot.
    a.data.slot = slot ∧
      -- The receiver does not mark the voter as an equivocator.
      w ∉ ((e.world n).state v).equivocatingIndices ∧
      -- Its latest vote lies between the duty slot and the current slot, the latter excluded.
      ∃ b : Attestation preset fork,
        ((e.world n).state v).latestMessages[w]? = some (LatestMessage.ofAttestation b) ∧
        slot ≤ b.data.slot ∧ b.data.slot < nowSlot ∧
        -- It carries the duty data or comes from a later epoch at an earlier signing event.
        (b.data = a.data ∨
          computeEpochAtSlot preset slot < computeEpochAtSlot preset b.data.slot ∧
          ∃ l < n, MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs w
            (e.world l).time ((e.world l).view w) ((e.world l).state w) b.data) := by
  -- The deadline leaves time for the vote to arrive before the following slot starts.
  have clock := mapError_ok_iff.mp current
  rw [e.genesisTimeMs_eq_of_honest start hwJ vote.genesis honest j] at clock
  obtain ⟨_, beginOk, began⟩ := slotStart_le_of_slotAtTime clock (UInt64.le_refl _)
  obtain ⟨_, _, prevOk, dueOk, -⟩ := id deadline
  have inside := fits.due_lt_slot receiptOk prevOk beginOk dueOk
  have late := (fits.before_boundary receiptOk prevOk beginOk deadline).le.trans
    (began.trans ready.1.le)
  have slots := Store.slotDuration_pos current
  obtain ⟨dataSlot, dataEpoch, -⟩ :=
    vote.data_head anchored anchorSlot start hwJ deadline dueOk inside
  -- The receiver cannot have evidence of an honest voter's equivocation.
  have empty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted (l : ℕ) : w ∉ ((e.world l).state v).equivocatingIndices := fun mem =>
    e.equivocatingIndices_honest slots (fun u hu x hx => by simp [start u hu, empty] at hx)
      l honest w mem hwJ
  -- After receipt, the rank of the latest vote cannot decrease.
  rcases vote.recorded_at_next_slot (last := time) sync anchored start hwJ honest committees
      dataSlot receiptOk current late ready (counted j) later
      ((e.monotone_time later).trans bounded) held notFuture checkpoint with
    ⟨m, read, rank⟩ | collision
  swap
  · exact (agree collision).elim
  obtain ⟨b, rfl, past, epoch, ⟨_, sent, signed⟩, duty⟩ :=
    e.exists_maySign_of_latestMessages anchored start honest hwJ read now
  rw [LatestMessage.ofAttestation_rank_of_gloas gloas,
    LatestMessage.ofAttestation_rank_of_gloas gloas, dataSlot] at rank
  refine ⟨dataSlot, counted n, b, read, rank, past, ?_⟩
  -- At equal target epochs the honest voter signed the same data.
  have le : computeEpochAtSlot preset slot ≤ computeEpochAtSlot preset b.data.slot :=
    UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp rank))
  rcases UInt64.lt_or_eq_of_le le with lt | eq
  · exact .inr ⟨lt, duty⟩
  obtain ⟨sentA, signedA⟩ := vote.signed_sent anchored start hwJ
  exact .inl (e.data_eq_of_signed_of_target_epoch slots sent sentA signed signedA hwJ
    (by rw [epoch, dataEpoch, eq]))

section LatestSigned

/-! ## The latest vote of an honest duty at the next slot -/

set_option hygiene false

local notation "S" j:arg u:arg => ((e.world j).state u)
local notation "T" j:arg => ((e.world j).time)
local notation "Ready" j:arg u:arg =>
  UpToDate config checks sources (T j) ((e.world j).view u) (S j u)
local notation "FitsFinal" n:arg v:arg a:arg j:arg w:arg =>
  ((S n v).getCheckpointBlock (Attestation.data a).beaconBlockRoot
    (S j w).finalizedCheckpoint.epoch = .ok (S j w).finalizedCheckpoint.root)
local notation "Nonzero" n:arg v:arg =>
  (∀ (r : Root) (b : BeaconBlock preset fork), (S n v).blocks[r]? = some b →
    b.stateRoot ≠ Vector.replicate 32 0)
local notation "Held" k:arg w:arg v:arg s:arg =>
  (∃ (a : Attestation preset fork) (m : Message preset fork), m ∈ (e.world k).view w ∧
    (v, a.data) ∈ statements config checks anchorState anchorBlock m ∧
    (S k w).latestMessages[v]? = some (LatestMessage.ofAttestation a) ∧ s ≤ a.data.slot)

variable {Δ k : ℕ} (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
  (admitted : BlocksAdmitted e 0 Δ (T k))
  {anchor : Store preset fork}
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  (anchorSlot : anchorBlock.slot = anchorState.slot)
  (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
  (start : ∀ u ∈ J, e.start u = anchor) {v w : ValidatorIndex} (hv : v ∈ J) (hw : w ∈ J)
  {s next : Slot} {c : CommitteeIndex} {d : ℕ} (nextOk : addChecked s 1 = .ok next)
  (deadline : IsAttestationDeadline fork config genesisTimeMs s d)
  -- These anchor and preset facts give each receiver the block of its finalized checkpoint.
  (sound : Invariant anchorState) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
  (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
include sync slots admitted anchored anchorSlot anchorBoundary start hv hw nextOk deadline sound
  positive window

omit nextOk in
/-- Later, a receiver's latest vote of the duty's voter is from the duty slot on, or stores collide.

It assumes delayed block admission, the anchor invariant and two epochs of block-root history. -/
theorem VoteAt.latest_signed_at_slot {n j : ℕ} {a : Attestation preset fork}
    {i : IndexedAttestation preset fork} {curr : Slot}
    -- At event `n` and time `d`, the voter `v` sends `a` as its vote for the duty in slot `s`.
    (vote : VoteAt e v s c d n a i)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : VoteCommittees (config := config) (checks := checks) (S n v) a)
    -- An attestation is due `due` milliseconds into a slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- That offset is less than the slot duration.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- No block of the voter's store at event `n` has a zero state root.
    (nonzero : Nonzero n v)
    -- The receiver's store at event `j` is up to date.
    (fixed : Ready j w)
    -- The current slot of the receiver's store at event `j` is `curr`.
    (current : (S j w).getCurrentSlot config = .ok curr)
    -- The receiver's slot is past the duty slot.
    (past : s < curr)
    -- The epoch of the duty slot is the receiver's current epoch or the one before it.
    (recent : computeEpochAtSlot preset s = computeEpochAtSlot preset curr ∨
      computeEpochAtSlot preset s = saturatingSub (computeEpochAtSlot preset curr) 1)
    -- The time of event `j` is at least a delay after the deadline `d`.
    (late : d + Δ ≤ T j)
    -- Event `k` is at or after event `j`.
    (later : j ≤ k)
    -- The voter's store reads the receiver's finalized checkpoint as the vote root's checkpoint.
    (compat : FitsFinal n v a j w) :
    -- At event `k`, the receiver's latest vote of `v` is one it saw `v` sign, from slot `s` on.
    Held k w v s ∨
      -- Otherwise two honest stores collide, at events with times at most `T k`.
      HonestCollision (e := e) (T k) := by
  have jBound : T j ≤ T k := e.monotone_time later
  have nBound : T n ≤ T k := by have := vote.atTime; omega
  rcases e.blocksAgree_or_collision (T k) with agree | collision
  swap
  · exact .inr collision
  have forward := fun u (hu : u ∈ J) j => e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u hu
  -- The voter holds the anchor block, so its state root is not zero.
  obtain ⟨_, -, anchorHeld⟩ := (forward v hv n).reachable.anchor_known
  -- So the receiver holds the block of its finalized checkpoint.
  have known := (forward w hw j).reachable.finalized_known sound (UInt64.le_of_eq anchorSlot)
    positive window (nonzero _ _ anchorHeld)
  -- The duty vote names a block that its voter holds, at the duty slot or earlier.
  obtain ⟨dataSlot, dataEpoch, head, headBlock, -, headKnown, dataRoot, notFuture⟩ :=
    vote.data_head anchored (UInt64.le_of_eq anchorSlot) start hv deadline dueOk inSlot
  -- Delayed admission delivers that block to the receiver.
  rcases e.blocks_of_partiallySynchronous sync admitted anchored hv hw (start v hv) (start w hw)
      (by rw [vote.atTime, Nat.max_zero]; omega) jBound fixed known (dataRoot ▸ headKnown)
      compat with ⟨votedKnown, -⟩ | collision
  swap
  · exact .inr collision
  -- The receiver reads the vote's target as the voter does.
  have targetRead := vote.data_target anchored anchorSlot anchorBoundary start hv nonzero
  obtain ⟨targetBoundary, targetBlock, targetBoundaryOk, targetKnown, targetLe, _⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have targetAbove := (forward v hv n).reachable.anchorSlot_le
    (UInt64.le_of_eq anchorSlot) targetKnown
  have receiverRead := Store.getCheckpointBlock_of_same_blocks (forward w hw j).reachable
    (agree v hv w hw n j nBound jBound) targetBoundaryOk (UInt64.le_trans targetAbove targetLe)
    ⟨headBlock, votedKnown⟩ targetRead
  -- No honest store counts an honest validator as an equivocator.
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted := e.equivocatingIndices_honest slots
    (fun u hu v hv => by simp [start u hu, anchorEmpty] at hv) j hw v
  rcases vote.recorded_at_slot (last := T k) sync anchored start hv hw committees current
      (by rw [dataEpoch]; exact recent) (by rw [dataSlot]; exact past) late fixed
      (fun member => counted member hv) later jBound votedKnown
      (by rw [dataSlot]; exact notFuture) receiverRead with
    ⟨latest, latestOk, rank⟩ | collision
  swap
  · exact .inr collision
  -- The latest vote has a signed origin, whose slot is at least the duty slot.
  obtain ⟨origin, m, seen, originEq, originSigned, -⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start hw latestOk
  subst originEq
  exact .inl ⟨origin, m, seen, originSigned, latestOk, vote.slot_le_of_latest_rank slots anchored
    start hv hw dataSlot dataEpoch latestOk rank seen originSigned rfl⟩

/-- Later, a receiver's latest vote of the duty's voter is from the duty slot on, or stores collide.

It assumes delayed block admission, the anchor invariant and two epochs of block-root history. -/
theorem VoteAt.latest_signed_at_next_slot {n j : ℕ} {a : Attestation preset fork}
    {i : IndexedAttestation preset fork}
    -- At event `n` and time `d`, the voter `v` sends `a` as its vote for the duty in slot `s`.
    (vote : VoteAt e v s c d n a i)
    -- The committee check passes whenever the voter's store reads the target state.
    (committees : VoteCommittees (config := config) (checks := checks) (S n v) a)
    -- An attestation is due `due` milliseconds into a slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- That offset is less than the slot duration.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- No block of the voter's store at event `n` has a zero state root.
    (nonzero : Nonzero n v)
    -- The receiver's store at event `j` is up to date.
    (fixed : Ready j w)
    -- The current slot of the receiver's store at event `j` is the next slot `next`.
    (current : (S j w).getCurrentSlot config = .ok next)
    -- The time of event `j` is at least a delay after the deadline `d`.
    (late : d + Δ ≤ T j)
    -- Event `k` is at or after event `j`.
    (later : j ≤ k)
    -- The voter's store reads the receiver's held finalized checkpoint at the vote's block root.
    (compat : FitsFinal n v a j w) :
    -- At event `k`, the receiver's latest vote of `v` is one it saw `v` sign, from slot `s` on.
    Held k w v s ∨
      -- Otherwise two honest stores collide, at events with times at most `T k`.
      HonestCollision (e := e) (T k) :=
  vote.latest_signed_at_slot sync slots admitted anchored anchorSlot anchorBoundary start hv hw
    deadline sound positive window committees dueOk inSlot nonzero fixed current
    (UInt64.lt_iff_toNat_lt.mpr (by
      have sum := (addChecked_ok_iff.mp nextOk).2
      simp only [UInt64.toNat_one] at sum
      omega))
    (epoch_recent_at_next_slot nextOk) late later compat

/-- From the next slot boundary, a receiver's latest message is a vote from the duty slot or later.

It assumes delayed block admission up to `T k`.

It also assumes the anchor invariant and two epochs of block-root history. -/
theorem Execution.latest_signed_of_duty
    -- Assigned honest validators vote in `[s, next)`, with votes that pass the committee check.
    (votes : VotesInSlots e s next)
    -- The voter `v` sits in the committee `c` of slot `s`.
    (duty : assignment.committee v s = some c)
    -- The execution starts at or before the deadline `d`.
    (started : e.startTime ≤ d)
    {following : UInt64}
    -- Slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- The delay `Δ` fits between each attestation deadline and the start of the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Some event `j`, at or before event `k`, is at the start of slot `next`.
    (boundary : ∃ j ≤ k, T j = following.toNat ∧
      -- The receiver's store at event `j` is up to date.
      Ready j w ∧
      -- Each duty vote's voter reads the receiver's held finalized checkpoint at the boundary.
      ∀ n a i, VoteAt e v s c d n a i → FitsFinal n v a j w)
    -- No block of a duty voter's store, at the event of its vote, has a zero state root.
    (nonzero : ∀ n a i, VoteAt e v s c d n a i → Nonzero n v) :
    -- At event `k`, the receiver's latest vote of `v` is one it saw `v` sign, from slot `s` on.
    Held k w v s ∨
      -- Otherwise two honest stores collide, at events with times at most `T k`.
      HonestCollision (e := e) (T k) := by
  have below : s < next := UInt64.lt_iff_toNat_lt.mpr (by
    have sum := (addChecked_ok_iff.mp nextOk).2
    simp only [UInt64.toNat_one] at sum
    omega)
  obtain ⟨n, a, i, vote, committees⟩ :=
    votes v hv s c d (UInt64.le_refl s) below duty deadline started
  obtain ⟨j, later, atTime, fixed, compat⟩ := boundary
  have ⟨startTime, due, startOk, dueOk, _⟩ := deadline
  have inSlot := fits.due_lt_slot nextOk startOk followingOk dueOk
  have current := e.getCurrentSlot_of_slot_start slots
    (e.genesisTimeMs_eq_of_honest start hv vote.genesis hw j) followingOk atTime fixed
  have late := fits.before_boundary nextOk startOk followingOk deadline
  exact vote.latest_signed_at_next_slot sync slots admitted anchored anchorSlot anchorBoundary start
    hv hw nextOk deadline sound positive window committees dueOk inSlot (nonzero n a i vote) fixed
    current (by omega) later (compat n a i vote)

/-- From any up-to-date event in the two-epoch window, a receiver's latest message holds the vote.

In that window the attestation handler still takes the vote, unlike one first processed later.

The receiver need not be up to date at the next slot boundary, which closes the window case. -/
theorem Execution.latest_signed_in_window
    -- Assigned honest validators vote in `[s, next)`, with votes that pass the committee check.
    (votes : VotesInSlots e s next)
    -- The voter `v` sits in the committee `c` of slot `s`.
    (duty : assignment.committee v s = some c)
    -- The execution starts at or before the deadline `d`.
    (started : e.startTime ≤ d)
    {following : UInt64}
    -- Slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- The delay `Δ` fits between each attestation deadline and the start of the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Event `j` is at or before event `k`.
    {curr : Slot} {j : ℕ} (later : j ≤ k)
    -- The current slot of the receiver's store at event `j` is `curr`.
    (atSlot : (S j w).getCurrentSlot config = .ok curr)
    -- The receiver's slot is past the duty slot.
    (past : s < curr)
    -- The epoch of the duty slot is the receiver's current epoch or the one before it.
    (recent : computeEpochAtSlot preset s = computeEpochAtSlot preset curr ∨
      computeEpochAtSlot preset s = saturatingSub (computeEpochAtSlot preset curr) 1)
    -- The time of event `j` is at least a delay after the deadline `d`.
    (late : d + Δ ≤ T j)
    -- The receiver's store at event `j` is up to date.
    (fixed : Ready j w)
    -- Each duty vote's voter reads the receiver's held finalized checkpoint at the event `j`.
    (compat : ∀ n a i, VoteAt e v s c d n a i → FitsFinal n v a j w)
    -- No block of a duty voter's store, at the event of its vote, has a zero state root.
    (nonzero : ∀ n a i, VoteAt e v s c d n a i → Nonzero n v) :
    -- At event `k`, the receiver's latest vote of `v` is one it saw `v` sign, from slot `s` on.
    Held k w v s ∨
      -- Otherwise two honest stores collide, at events with times at most `T k`.
      HonestCollision (e := e) (T k) := by
  have below : s < next := UInt64.lt_iff_toNat_lt.mpr (by
    have sum := (addChecked_ok_iff.mp nextOk).2
    simp only [UInt64.toNat_one] at sum
    omega)
  obtain ⟨n, a, i, vote, committees⟩ :=
    votes v hv s c d (UInt64.le_refl s) below duty deadline started
  have ⟨startTime, due, startOk, dueOk, _⟩ := deadline
  have inSlot := fits.due_lt_slot nextOk startOk followingOk dueOk
  exact vote.latest_signed_at_slot sync slots admitted anchored anchorSlot anchorBoundary start
    hv hw deadline sound positive window committees dueOk inSlot (nonzero n a i vote) fixed atSlot
    past recent late later (compat n a i vote)

/-- Under prompt processing, a later receiver's latest message is a vote from the duty slot on.

It assumes delayed block admission up to `T k`, the anchor invariant and two epochs of history. -/
theorem Execution.latest_signed_of_prompt
    -- Assigned honest validators vote in `[s, next)`, with votes that pass the committee check.
    (votes : VotesInSlots e s next)
    -- The voter `v` sits in the committee `c` of slot `s`.
    (duty : assignment.committee v s = some c)
    -- The execution starts at or before the deadline `d`.
    (started : e.startTime ≤ d)
    {following : UInt64}
    -- Slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- The delay `Δ` fits between each attestation deadline and the start of the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest receivers are up to date at and just before each slot start up to `T k`.
    (prompt : Prompt e (T k))
    -- The start of slot `next` is before the time of event `k`.
    (after : following.toNat < T k)
    -- Each duty vote's voter reads the receiver's held finalized checkpoint at the boundary.
    (compat : ∀ j, T j = following.toNat → Ready j w →
      ∀ n a i, VoteAt e v s c d n a i → FitsFinal n v a j w)
    -- No block of a duty voter's store, at the event of its vote, has a zero state root.
    (nonzero : ∀ n a i, VoteAt e v s c d n a i → Nonzero n v) :
    -- At event `k`, the receiver's latest vote of `v` is one it saw `v` sign, from slot `s` on.
    Held k w v s ∨
      -- Otherwise two honest stores collide, at events with times at most `T k`.
      HonestCollision (e := e) (T k) := by
  have ⟨startTime, _, startOk, _, _⟩ := deadline
  have boundary := fits.before_boundary nextOk startOk followingOk deadline
  -- The receiver is up to date at an event at the start of the next slot.
  obtain ⟨⟨j, atTime, fixed⟩, -⟩ :=
    prompt w hw next following followingOk (by omega) (Nat.le_of_lt after)
  -- That event is before `k`, since its time is earlier.
  have later : j ≤ k := by
    by_contra! beyond
    have back : T k ≤ T j := e.monotone_time (Nat.le_of_lt beyond)
    omega
  exact e.latest_signed_of_duty sync slots admitted anchored anchorSlot anchorBoundary start hv hw
    nextOk deadline sound positive window votes duty started followingOk fits
    ⟨j, later, atTime, fixed, compat j atTime fixed⟩ nonzero

end LatestSigned

end EthLib.Consensus.Models.Network
