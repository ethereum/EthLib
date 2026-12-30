module

public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.HonestAttestationList
public import EthLib.Consensus.Proofs.VoteInclusion
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.Transition.SigningContextKept
import EthLib.Consensus.Proofs.Transition.RunKept
import Batteries.Data.UInt

/-!
# Proofs: an honest proposer's attestation steps accept honest votes across nodes

From Electra, honest votes whose target lies on the proposer's chain pass at its advanced state.

After slashings, a minimum cover of aggregates with those data gives their signers the target flag.

Each result holds unless two stores hold different blocks at one root.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A slot keeps both justified checkpoints in an epoch; past epoch 1 a new one shifts them. -/
private theorem slot_justified {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) :
    (getCurrentEpoch after = getCurrentEpoch state →
        after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
          after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint) ∧
      (getCurrentEpoch state < getCurrentEpoch after → GENESIS_EPOCH + 1 < getCurrentEpoch state →
        after.previousJustifiedCheckpoint = state.currentJustifiedCheckpoint) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := frame_processSlot run.cachedOk
  have cachedEpoch := getCurrentEpoch_toNat run.cached
  rw [cachedFrame.slot] at cachedEpoch
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  have stateEpoch := getCurrentEpoch_toNat state
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
    obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
    have moved : getCurrentEpoch state ≠ getCurrentEpoch run.result := by
      intro equal
      have := congrArg UInt64.toNat equal
      omega
    refine ⟨fun equal => absurd equal.symm moved, fun _ started => ?_⟩
    rw [frame.previousJustified]
    rcases processJustificationAndFinalization_reads justifiedOk with ⟨early, -⟩ |
      ⟨-, _, _, _, _, _, -, -, -, -, -, weighed⟩
    · have earlyNat := UInt64.le_iff_toNat_le.mp early
      rw [getCurrentEpoch_toNat, cachedFrame.slot, toNat_genesisEpoch_add_one] at earlyNat
      have startedNat := UInt64.lt_iff_toNat_lt.mp started
      rw [toNat_genesisEpoch_add_one] at startedNat
      omega
    · exact (weighJustificationAndFinalization_checkpoints weighed).1.trans
        cachedFrame.currentJustified
  · have epochs := nextSlot_epoch_of_inside run.next_toNat inside
    rw [AdvanceSlotRun.result, same]
    refine ⟨fun _ => ⟨cachedFrame.currentJustified, cachedFrame.previousJustified⟩,
      fun later => ?_⟩
    have laterNat := UInt64.lt_iff_toNat_lt.mp later
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at laterNat
    dsimp only at laterNat
    omega

/-- A later state of one fork, with all that the checks of a vote read in the earlier one. -/
private structure Follows (one two : BeaconState preset fork) : Prop where
  run : RunKept one two
  context : SigningContextKept one two
  inside : getCurrentEpoch two = getCurrentEpoch one →
    two.currentJustifiedCheckpoint = one.currentJustifiedCheckpoint ∧
      two.previousJustifiedCheckpoint = one.previousJustifiedCheckpoint
  next : (getCurrentEpoch two).toNat = (getCurrentEpoch one).toNat + 1 →
    GENESIS_EPOCH + 1 < getCurrentEpoch one →
      two.previousJustifiedCheckpoint = one.currentJustifiedCheckpoint

private theorem Follows.refl (state : BeaconState preset fork) : Follows state state :=
  ⟨.refl _, .refl _, fun _ => ⟨rfl, rfl⟩, fun next => absurd next (by omega)⟩

private theorem Follows.trans {one two three : BeaconState preset fork} (first : Follows one two)
    (second : Follows two three) : Follows one three := by
  have low := UInt64.le_iff_toNat_le.mp first.run.later
  have high := UInt64.le_iff_toNat_le.mp second.run.later
  refine ⟨first.run.trans second.run, first.context.trans second.context, fun equal => ?_,
    fun next late => ?_⟩
  · have equalNat := congrArg UInt64.toNat equal
    have middle : getCurrentEpoch two = getCurrentEpoch one := UInt64.toNat_inj.mp (by omega)
    obtain ⟨current, previous⟩ := second.inside (equal.trans middle.symm)
    obtain ⟨current', previous'⟩ := first.inside middle
    exact ⟨current.trans current', previous.trans previous'⟩
  · by_cases middle : getCurrentEpoch two = getCurrentEpoch one
    · have middleNat := congrArg UInt64.toNat middle
      exact (second.next (by omega) (middle ▸ late)).trans (first.inside middle).1
    · have differ : (getCurrentEpoch two).toNat ≠ (getCurrentEpoch one).toNat :=
        fun same => middle (UInt64.toNat_inj.mp same)
      have last : getCurrentEpoch three = getCurrentEpoch two := UInt64.toNat_inj.mp (by omega)
      exact (second.inside last).2.trans (first.next (by omega) late)

private theorem follows_slot {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) : Follows state after where
  run := runKept_advanceSlot computed
  context := signingContextKept_advanceSlot computed
  inside := (slot_justified computed).1
  next moved late := (slot_justified computed).2
    (UInt64.lt_iff_toNat_lt.mpr (by omega)) late

private theorem follows_block {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    Follows state after := by
  have frame := frame_processBlock computed
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    apply UInt64.toNat_inj.mp
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, frame.slot]
  exact ⟨runKept_processBlock computed, signingContextKept_processBlock computed,
    fun _ => ⟨frame.currentJustified, frame.previousJustified⟩,
    fun next => absurd next (by rw [epoch]; omega)⟩

private theorem follows_slots {state after : BeaconState preset fork} {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) : Follows state after :=
  relation_of_processSlots Follows Follows.refl Follows.trans follows_slot computed

private theorem follows_transition {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validate : Bool}
    (computed : stateTransition config checks engine state signed validate = .ok after) :
    Follows state after :=
  relation_of_stateTransition Follows Follows.refl Follows.trans follows_slot follows_block computed

/-- A vote stays recent through the next epoch, and its source is the matching checkpoint. -/
private theorem Follows.recent_source {target other : BeaconState preset fork}
    -- The state of the target runs on to the state that checks the vote.
    (follows : Follows target other) {data : AttestationData}
    -- The vote targets the epoch of the first state.
    (epoch : data.target.epoch = getCurrentEpoch target)
    -- That epoch is past the first two, so the epoch step runs justification.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch target)
    -- The voter reads its source at the target.
    (source : data.source = target.currentJustifiedCheckpoint)
    -- The check runs by the end of the next epoch.
    (window : (getCurrentEpoch other).toNat ≤ (getCurrentEpoch target).toNat + 1) :
    -- The target is recent.
    (data.target.epoch = getPreviousEpoch other ∨ data.target.epoch = getCurrentEpoch other) ∧
      -- The source matches the justified checkpoint for that epoch.
      data.source = if data.target.epoch = getCurrentEpoch other then
        other.currentJustifiedCheckpoint else other.previousJustifiedCheckpoint := by
  by_cases same : data.target.epoch = getCurrentEpoch other
  · refine ⟨.inr same, ?_⟩
    rw [ite_eq_left same, source, (follows.inside (same.symm.trans epoch)).1]
  -- Exactly one epoch step moved the current checkpoint to the previous one.
  have low := UInt64.le_iff_toNat_le.mp follows.run.later
  have lateNat := UInt64.lt_iff_toNat_lt.mp late
  have epochNat := congrArg UInt64.toNat epoch
  have previousNat := getPreviousEpoch_toNat other
  have differ : (getCurrentEpoch other).toNat ≠ (getCurrentEpoch target).toNat :=
    fun h => same (epoch.trans (UInt64.toNat_inj.mp h).symm)
  refine ⟨.inl (UInt64.toNat_inj.mp (by omega)), ?_⟩
  rw [ite_eq_right same, source, follows.next (by omega) late]

/-- A checked vote passes in each later state through the next epoch and sets the target flag. -/
private theorem vote_passes {budget scoreBound : Nat}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {target other : BeaconState preset fork} {attestation : Attestation preset fork}
    -- The parent slot of the block, and the target state `target` runs on to `other`.
    (parentSlot : Slot) (follows : Follows target other)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots covers two epochs.
    (wide : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the length of the buffer of block roots fits in 64 bits.
    (slotRoom : other.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The effective balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The product of effective balance increment and base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the reward budget and its participation lists match the registry.
    (holds : WithinBudget budget scoreBound other) (participation : ParticipationMatches other)
    -- The budget plus 64 times the base reward ceiling for each validator fits in 64 bits.
    (room : budget + other.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch is the epoch of the target state.
    (epoch : attestation.data.target.epoch = getCurrentEpoch target)
    -- The target epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch target)
    -- The target is the epoch of the vote slot.
    (slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The source is the current justified checkpoint of the target state.
    (source : attestation.data.source = target.currentJustifiedCheckpoint)
    -- The state is at most one epoch past the target.
    (window : (getCurrentEpoch other).toNat ≤ (getCurrentEpoch target).toNat + 1)
    -- The minimum inclusion delay has passed.
    (delay : attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
      other.slot.toNat)
    -- The vote predates the block.
    (past : attestation.data.slot.toNat < other.slot.toNat)
    -- The vote passes the committee check at the target state.
    (committees : checkAttestationCommittees target attestation = .ok ())
    -- The target state reads the indexed vote, with a valid signature.
    (valid : ∃ indexed, getIndexedAttestation target attestation
         = .ok indexed ∧
      isValidIndexedAttestation config checks target indexed = .ok true)
    -- From Gloas, a vote for a block of its own slot has index 0.
    (payload : .glamsterdam ≤ fork →
      isAttestationSameSlot other attestation.data = .ok true → attestation.data.index = 0)
    -- From Gloas, each pending payment has room.
    (paid : PaymentRoom other)
    -- The proposer is in the registry.
    (proposer : ∃ index, getBeaconProposerIndex other = .ok index ∧
      index.toNat < other.validators.data.size) :
    -- The attestation step succeeds.
    ∃ after, processAttestation config checks other parentSlot attestation = .ok after ∧
      -- When the target root is the root of its epoch in the state,
      ∀ attesters, getAttestingIndices other attestation = .ok attesters →
        getBlockRoot other attestation.data.target.epoch = .ok attestation.data.target.root →
        -- each attester then has the target flag of that epoch.
        ∀ attester ∈ attesters, TargetFlagAt
          (recentParticipation after (Nat.le_trans (by decide) electra)
            (attestation.data.target.epoch == getCurrentEpoch other)) attester.toNat := by
  have low := UInt64.le_iff_toNat_le.mp follows.run.later
  have slotNat := congrArg UInt64.toNat (slotEpoch.symm.trans epoch)
  have fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch target :=
    (slotEpoch.symm.trans epoch) ▸ getCurrentEpoch_le_activityFixedEpoch target
  obtain ⟨checked, indexedOk⟩ := (RunKept.refl target).attestationChecks electra
    follows.run (.refl target) follows.context (by omega) fixed (by omega) (by omega) slotEpoch
    committees valid
  obtain ⟨recent, sourceOk⟩ := follows.recent_source epoch late source window
  exact processAttestation_exists_ok (Nat.le_trans (by decide) electra) parentSlot roots
    wide slotRoom increment scaled holds participation room recent
    slotEpoch past delay (fun h => absurd (Nat.le_trans (by decide) electra) (Nat.not_le_of_lt h))
    checked sourceOk payload paid indexedOk proposer

/-- The state of a checkpoint runs on to each state that a store advances from a descendant. -/
private theorem follows_of_store {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor with one setting of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block sits at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot) {checkpoint : Checkpoint}
    {root : Root} {block : BeaconBlock preset fork} {start slot : Slot}
    {base target headState state : BeaconState preset fork}
    -- In the chain of `root`, the checkpoint block of the checkpoint epoch is the checkpoint root.
    (walk : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The checkpoint epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- The store holds the state `base` at the checkpoint root.
    (baseFound : store.blockStates[checkpoint.root]? = some base)
    -- The lookahead of `base` at the start is the checkpoint state `target`.
    (targetOk : lookaheadState config checks base start = .ok target)
    -- The store holds the state `headState` at `root`.
    (stateFound : store.blockStates[root]? = some headState)
    -- The lookahead of `headState` at `slot` is `state`.
    (advanced : lookaheadState config checks headState slot = .ok state)
    -- The advanced state is at or after the checkpoint start slot.
    (after : start ≤ state.slot) : Follows target state := by
  have headSlot := reached.reachable.blockState_slot_eq anchorSlot found stateFound
  have bound : start ≤ max block.slot slot := by
    have afterNat := UInt64.le_iff_toNat_le.mp after
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_max]
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, slots⟩ | ⟨-, rfl⟩
    · rw [(processSlots_slot slots).2] at afterNat
      omega
    · rw [headSlot] at afterNat
      omega
  obtain ⟨boundary, boundaryOk, follows⟩ := reached.relation_of_checkpointLookahead Follows
    Follows.refl Follows.trans follows_transition
    (fun mid le transition => relation_of_processSlots_of_stateTransition Follows
      Follows.trans follows_slots follows_block mid le transition)
    follows_slots (UInt64.le_of_eq anchorSlot) walk found startOk bound baseFound stateFound
    advanced
  rw [targetOk, Except.ok.injEq] at boundaryOk
  exact boundaryOk ▸ follows

/-- A state that differs only by the writes of attestation steps follows the first. -/
private theorem follows_of_writes {state other : BeaconState preset fork}
    (shaped : DiffersByAttestationWrites state other) : Follows state other := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  exact ⟨⟨UInt64.le_refl _, Nat.le_refl _, fun _ _ => rfl, .refl _ _⟩,
    ⟨List.prefix_refl _, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun next => absurd next (Nat.succ_ne_self _).symm⟩

/-- A vote that some earlier state of the same chain accepts, with the reads of its target. -/
private structure Ready (config : Config) (checks : SignatureChecks)
    (other : BeaconState preset fork)
     (attestation : Attestation preset fork) : Prop where
  sound : ∃ target : BeaconState preset fork, Follows target other ∧
    attestation.data.target.epoch = getCurrentEpoch target ∧
    GENESIS_EPOCH + 1 < getCurrentEpoch target ∧
    attestation.data.source = target.currentJustifiedCheckpoint ∧
    (getCurrentEpoch other).toNat ≤ (getCurrentEpoch target).toNat + 1 ∧
    checkAttestationCommittees target attestation = .ok () ∧
    ∃ indexed, getIndexedAttestation target attestation  = .ok indexed ∧
      isValidIndexedAttestation config checks target indexed = .ok true
  slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot
  delay : attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
    other.slot.toNat
  past : attestation.data.slot.toNat < other.slot.toNat
  root : getBlockRoot other attestation.data.target.epoch = .ok attestation.data.target.root
  payload : .glamsterdam ≤ fork →
    isAttestationSameSlot other attestation.data = .ok true → attestation.data.index = 0

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An honest vote is ready for the proposer that builds on a chain with the same target. -/
private theorem ready_of_vote {anchor : Store preset fork} (electra : .pectra ≤ fork)
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block sits at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block sits at the start of an epoch.
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest validator starts from that anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    -- Honest stores up to `last` agree on every block they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- No block that an honest store holds up to `last` has a zero state root.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The proposer is honest and acts by time `last`.
    {p : ValidatorIndex} (proposer : p ∈ J) {k : ℕ} (kBound : (e.world k).time ≤ last)
    {parent : Root} {parentBlock : BeaconBlock preset fork}
    -- The proposer's store holds `parentBlock` at `parent`.
    (parentFound : ((e.world k).state p).blocks[parent]? = some parentBlock)
    -- The parent block is not the anchor block.
    (notAnchor : parentBlock ≠ anchorBlock) {parentState state : BeaconState preset fork}
    -- The proposer's store holds `parentState` at `parent`.
    (stateFound : ((e.world k).state p).blockStates[parent]? = some parentState)
    -- The proposer advances the parent state to its proposal slot.
    {slot : Slot} (advanced : lookaheadState config checks parentState slot = .ok state)
    -- The slot of `state` plus the length of the buffer of block roots fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The voter is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {duty : Slot} {committeeIndex : CommitteeIndex}
    {time n : ℕ} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    -- The voter sends the vote from its store after `n` events.
    (vote : VoteAt e v duty committeeIndex time n attestation indexed)
    -- That event is no later than `last`.
    (nBound : (e.world n).time ≤ last)
    -- The vote passes the committee check at the state of its target in the voter store.
    (committees : VoteCommittees (config := config) (checks := checks) ((e.world n).state v)
      attestation)
    -- The chain of the proposer passes through the target of the vote.
    (sameTarget : ((e.world k).state p).getCheckpointBlock parent
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- The target epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < attestation.data.target.epoch)
    -- The state is at most one epoch past the target.
    (window : (getCurrentEpoch state).toNat ≤ attestation.data.target.epoch.toNat + 1)
    -- The minimum inclusion delay has passed.
    (delay : attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
      state.slot.toNat)
    -- The vote predates the block.
    (past : attestation.data.slot.toNat < state.slot.toNat)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The vote is ready at the state of the proposer,
    Ready config checks state attestation ∧
      -- which reads the voter among its attesters.
      ∃ attesters, getAttestingIndices state attestation = .ok attesters ∧
        v ∈ attesters := by
  have reachable := e.reachable (fun u hu => (start u hu).symm ▸ Store.Reachable.anchor anchored)
  have forward := e.forwardReachableWith
    (fun u hu => (start u hu).symm ▸ Store.ForwardReachableWith.anchor anchored)
  have voterWalk := vote.data_target anchored anchorSlot anchorAtBoundary start honest
    (nonzero v honest n nBound)
  obtain ⟨head, block, headState, voterState, -, headFound, headStored, voterOk, dataOk⟩ :=
    vote.honestData
  have headStored := Store.blockState_ok_iff.mp headStored
  obtain ⟨dataIndex, -, dataSlot, dataHead, dataSource, dataEpoch⟩ :=
    getAttestationData_eq_ok_iff.mp dataOk
  rw [dataHead] at voterWalk
  have slotEpoch : attestation.data.target.epoch =
      computeEpochAtSlot preset attestation.data.slot := by
    rw [dataEpoch, dataSlot]; rfl
  -- The state of the target in the store of the voter.
  obtain ⟨withTarget, target, stored, read, readable, valid⟩ := vote.reads
  have targetCommittees := committees withTarget target stored read
  obtain ⟨base, first, baseFound, firstOk, targetOk⟩ :=
    e.targetState_fixedChecks anchored start honest stored read
  obtain ⟨-, firstNat⟩ := computeStartSlotAtEpoch_ok_iff.mp firstOk
  have lateNat := UInt64.lt_iff_toNat_lt.mp late
  have dataEpochNat := congrArg UInt64.toNat dataEpoch
  rw [getCurrentEpoch_toNat] at dataEpochNat
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.div_zero] at dataEpochNat
      omega
    · exact positive
  have firstVoter : first.toNat ≤ voterState.slot.toNat := by
    rw [firstNat, dataEpochNat]
    exact Nat.div_mul_le_self _ _
  have slotNat := congrArg UInt64.toNat dataSlot
  have firstState : first.toNat ≤ state.slot.toNat := by omega
  have voterFollows : Follows target voterState := follows_of_store (forward n v honest) anchorSlot
    voterWalk headFound firstOk baseFound targetOk headStored voterOk
    (UInt64.le_iff_toNat_le.mpr firstVoter)
  -- The proposer holds the same state for the block of the target.
  have baseProposer : ((e.world k).state p).blockStates[attestation.data.target.root]? =
      some base := by
    have known : ∃ block, ((e.world k).state p).blocks[attestation.data.target.root]? =
        some block := by
      obtain ⟨_, node, -, walked, rooted⟩ := Store.getCheckpointBlock_walk_root sameTarget
      obtain ⟨block, found, -⟩ := Store.getAncestor_le walked
      exact ⟨block, rooted ▸ found⟩
    obtain ⟨targetBlock, known⟩ := known
    obtain ⟨other, otherFound, -⟩ := (reachable k p proposer).blockStatesFromParents known
    have same := e.blockStates_eq anchored (start v honest) (start p proposer)
      (agree v honest p proposer n k nBound kBound) baseFound otherFound
    exact same ▸ otherFound
  have follows : Follows target state := follows_of_store (forward k p proposer) anchorSlot
    sameTarget parentFound firstOk baseProposer targetOk stateFound advanced
    (UInt64.le_iff_toNat_le.mpr firstState)
  -- The state of the target is in the target epoch.
  have targetSlot : first ≤ target.slot := by
    rcases lookaheadState_eq_ok_iff.mp targetOk with ⟨-, slots⟩ | ⟨le, rfl⟩
    · exact (processSlots_slot slots).2 ▸ UInt64.le_refl _
    · exact le
  have targetEpoch : attestation.data.target.epoch = getCurrentEpoch target := by
    apply UInt64.toNat_inj.mp
    have high := UInt64.le_iff_toNat_le.mp voterFollows.run.later
    have low := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
      (UInt64.le_iff_toNat_le.mp targetSlot)
    rw [firstNat, Nat.mul_div_cancel _ positive] at low
    have same := congrArg UInt64.toNat dataEpoch
    have targetNat := getCurrentEpoch_toNat target
    omega
  have source : attestation.data.source = target.currentJustifiedCheckpoint :=
    dataSource.trans (voterFollows.inside (dataEpoch.symm.trans targetEpoch)).1
  have window' : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch target).toNat + 1 := by
    rw [← targetEpoch]; exact window
  have anchorLe : anchorState.slot ≤ voterState.slot := by
    have le := (reachable n v honest).anchorSlot_le_of_blockState headStored
    rcases lookaheadState_eq_ok_iff.mp voterOk with ⟨-, slots⟩ | ⟨-, rfl⟩
    · have bounds := processSlots_slot slots
      rw [bounds.2]
      exact UInt64.le_trans le (UInt64.le_of_lt bounds.1)
    · exact le
  have anchorFirst : anchorState.slot ≤ first :=
    le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch
      (by rw [← anchorSlot]; exact anchorAtBoundary) anchorLe (by
        rw [show computeEpochAtSlot preset voterState.slot = attestation.data.target.epoch
          from dataEpoch.symm]
        exact firstOk)
  have within : state.slot.toNat ≤
      first.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have reach := roots.reach
    have stateNat := getCurrentEpoch_toNat state
    have bound := Nat.lt_mul_div_succ state.slot.toNat positive
    have up := Nat.mul_le_mul_left preset.SLOTS_PER_EPOCH.toNat
      (show state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 ≤
        attestation.data.target.epoch.toNat + 2 by omega)
    have ends : preset.SLOTS_PER_EPOCH.toNat * (attestation.data.target.epoch.toNat + 2) =
        first.toNat + 2 * preset.SLOTS_PER_EPOCH.toNat := by
      rw [firstNat, Nat.mul_comm, Nat.add_mul]
    omega
  -- Each root in the history of the proposer's state is the block of its chain at that slot.
  have history : ∀ {query : Slot} {root : Root}, getBlockRootAtSlot state query = .ok root →
      anchorState.slot ≤ query → (·.root) <$>
        ((e.world k).state p).getAncestor ⟨parent, .pending⟩ query = .ok root :=
    fun rootRead after => (reachable k p proposer).lookahead_history_ancestor_of_ne_anchor
      (UInt64.le_of_eq anchorSlot) (nonzero p proposer k kBound) stateFound
      (fun other found => by
        rw [parentFound] at found
        simp only [Option.some.injEq] at found
        exact found ▸ notAnchor) advanced rootRead after .pending
  -- The history of the proposer's state names the block of the target.
  have rootOk : getBlockRoot state attestation.data.target.epoch =
      .ok attestation.data.target.root := by
    obtain ⟨root, rootRead⟩ := getBlockRootAtSlot_exists (state := state) (slot := first)
      (by omega) (by omega) within (by omega)
    have walked := history rootRead anchorFirst
    have rootEq : root = attestation.data.target.root := by
      obtain ⟨_, node, startOk, reached, rooted⟩ := Store.getCheckpointBlock_walk_root sameTarget
      rw [firstOk, Except.ok.injEq] at startOk
      subst startOk
      rw [reached] at walked
      simp only [Functor.map, Except.map, Except.ok.injEq] at walked
      exact walked.symm.trans rooted
    exact getBlockRoot_ok_iff.mpr ⟨first, firstOk, rootEq ▸ rootRead⟩
  -- From Gloas a vote that the state reads as one for its own slot has index 0.
  have payload : .glamsterdam ≤ fork →
      isAttestationSameSlot state attestation.data = .ok true → attestation.data.index = 0 := by
    intro _ yes
    refine eq_zero_of_attestationDataIndex_of_eq electra dataIndex ?_
    rw [← dataSlot]
    have firstData : first.toNat ≤ attestation.data.slot.toNat := by omega
    have firstPositive : 0 < first.toNat := by
      rw [firstNat]; exact Nat.mul_pos (by omega) positive
    have notZero : attestation.data.slot ≠ 0 := by
      intro zero
      rw [zero] at firstData
      simp at firstData
      omega
    unfold isAttestationSameSlot at yes
    rw [ite_eq_right notZero] at yes
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] at yes
    obtain ⟨_, slotRead, previousRoot, previousRead, rfl, differ⟩ := yes
    have anchorNat := UInt64.le_iff_toNat_le.mp anchorFirst
    have walkSlot := history slotRead (UInt64.le_iff_toNat_le.mpr (by omega))
    obtain ⟨node, reached, rooted⟩ := map_ok_iff.mp walkSlot
    obtain ⟨held, heldFound, heldLe⟩ := Store.getAncestor_le reached
    have sameBlock : block = held := agree v honest p proposer n k nBound kBound _ _ _ headFound
      (by rw [← heldFound, rooted, dataHead])
    have heldNat := UInt64.le_iff_toNat_le.mp heldLe
    have headSlot := (reachable n v honest).blockState_slot_eq anchorSlot headFound headStored
    have aboveNat := UInt64.le_iff_toNat_le.mp
      ((reachable n v honest).anchorSlot_le_of_blockState headStored)
    have previousNat : (attestation.data.slot - 1).toNat = attestation.data.slot.toNat - 1 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    apply UInt64.toNat_inj.mp
    rw [headSlot] at aboveNat
    by_contra earlier
    rw [sameBlock] at earlier aboveNat
    -- The block of the vote is then before the slot, so the slot before has its root too.
    have stay := Store.getAncestor_of_le (fork := fork) (node := node) heldFound
      (slot := attestation.data.slot - 1) (UInt64.le_iff_toNat_le.mpr (by omega))
    have walkPrevious := history previousRead (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [Store.getAncestor_trans (UInt64.le_iff_toNat_le.mpr (by omega)) reached, stay]
      at walkPrevious
    simp only [Functor.map, Except.map, Except.ok.injEq] at walkPrevious
    exact differ (rooted.symm.trans walkPrevious)
  refine ⟨⟨⟨target, follows, targetEpoch, targetEpoch ▸ late, source, window', targetCommittees,
    indexed, readable, valid⟩, slotEpoch, delay, past, rootOk, payload⟩, ?_⟩
  obtain ⟨attesters, attestersOk, data⟩ := getAttestingIndices_of_getIndexedAttestation readable
  have low := UInt64.le_iff_toNat_le.mp follows.run.later
  have epochNat := congrArg UInt64.toNat (slotEpoch.symm.trans targetEpoch)
  have fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch target :=
    (slotEpoch.symm.trans targetEpoch) ▸ getCurrentEpoch_le_activityFixedEpoch target
  refine ⟨attesters, (follows.run.getAttestingIndices_eq (by omega) fixed (by omega)).trans
    attestersOk, ?_⟩
  have alone := vote.alone
  rw [data] at alone
  simp only at alone
  rw [alone]
  exact List.mem_singleton.mpr rfl

/-- The proposer's attestation steps accept honest votes for its chain, or honest stores collide. -/
theorem Execution.foldlM_processAttestation_of_honest_votes {anchor : Store preset fork}
    {budget scoreBound : ℕ}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block sits at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block sits at the start of an epoch.
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest validator starts from that anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    -- No block that an honest store holds up to `last` has a zero state root.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas it covers two epochs.
    (wide : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The effective balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The product of effective balance increment and base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The proposer `p` is honest and acts by time `last`.
    {p : ValidatorIndex} (proposer : p ∈ J) {k : ℕ} (kBound : (e.world k).time ≤ last)
    {parent : Root} {parentBlock : BeaconBlock preset fork}
    -- The proposer's store holds `parentBlock` at `parent`.
    (parentFound : ((e.world k).state p).blocks[parent]? = some parentBlock)
    -- The parent block is not the anchor block.
    (notAnchor : parentBlock ≠ anchorBlock) {parentState state : BeaconState preset fork}
    -- The proposer's store holds `parentState` at `parent`.
    (stateFound : ((e.world k).state p).blockStates[parent]? = some parentState)
    -- The proposer advances the parent state to the slot `slot`.
    {slot : Slot} (advanced : lookaheadState config checks parentState slot = .ok state)
    -- The proposer index at `state` is `p`.
    (turn : getBeaconProposerIndex state = .ok p)
    -- The proposer index lies in the validator registry.
    (registered : p.toNat < state.validators.data.size)
    -- The slot of `state` plus the length of the buffer of block roots fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The state is within the reward budget and its participation lists match the registry.
    (holds : WithinBudget budget scoreBound state) (participation : ParticipationMatches state)
    -- From Gloas the pending payments of the builders leave room for the weight of the voters.
    (paid : PaymentRoom state) {votes : List (Attestation preset fork)}
    -- The reward budget leaves 64-bit room for all votes and the block.
    (room : budget + votes.length * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Each vote of the list is the duty vote of an honest validator, made from its own store.
    (sent : ∀ attestation ∈ votes, ∃ v ∈ J, ∃ duty committeeIndex time n indexed,
      VoteAt e v duty committeeIndex time n attestation indexed ∧ (e.world n).time ≤ last)
    -- It passes the committee check at the state of its target in the store of the voter.
    (committees : ∀ attestation ∈ votes, ∀ v ∈ J, ∀ duty committeeIndex time n indexed,
      VoteAt e v duty committeeIndex time n attestation indexed →
        VoteCommittees (config := config) (checks := checks) ((e.world n).state v) attestation)
    -- The chain of the proposer passes through the target of each vote.
    (sameTarget : ∀ attestation ∈ votes, ((e.world k).state p).getCheckpointBlock parent
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- The target is past the first two epochs.
    (late : ∀ attestation ∈ votes, GENESIS_EPOCH + 1 < attestation.data.target.epoch)
    -- The block comes after the vote, past the inclusion delay, by the end of the next epoch.
    (timely : ∀ attestation ∈ votes,
      attestation.data.slot.toNat < state.slot.toNat ∧
      attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
        state.slot.toNat ∧
      (getCurrentEpoch state).toNat ≤ attestation.data.target.epoch.toNat + 1) :
    -- The attestation steps take all of the votes, one after the other.
    (∃ after, votes.foldlM (processAttestation config checks · parentBlock.slot ·) state =
        .ok after ∧
      -- Each voter ends with the target flag of the epoch of its vote.
      ∀ attestation ∈ votes, ∀ v duty committeeIndex time n indexed, v ∈ J →
        VoteAt e v duty committeeIndex time n attestation indexed → (e.world n).time ≤ last →
        TargetFlagAt (recentParticipation after (Nat.le_trans (by decide) electra)
          (attestation.data.target.epoch == getCurrentEpoch state)) v.toNat) ∨
      -- Otherwise two honest stores hold different blocks at one root, a hash collision.
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  left
  have each : ∀ attestation ∈ votes, ∀ v duty committeeIndex time n indexed, v ∈ J →
      VoteAt e v duty committeeIndex time n attestation indexed → (e.world n).time ≤ last →
      Ready config checks state attestation ∧
        ∃ attesters, getAttestingIndices state attestation = .ok attesters ∧
          v ∈ attesters := fun attestation member v _ _ _ _ _ honest vote bound =>
    ready_of_vote electra anchored anchorSlot anchorAtBoundary start agree nonzero roots
      proposer kBound parentFound notAnchor stateFound advanced slotRoom honest vote bound
      (committees attestation member v honest _ _ _ _ _ vote)
      (sameTarget attestation member) (late attestation member)
      (timely attestation member).2.2 (timely attestation member).2.1
      (timely attestation member).1 ring
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  -- Each vote passes at every state that earlier votes of the list reach, and flags its voters.
  obtain ⟨after, folded, flagged⟩ := foldlM_processAttestation_of_accepted_from altair increment
    scaled (by omega) (by omega) (by omega)
    (fun attestation index =>
      ∃ attesters, getAttestingIndices state attestation = .ok attesters ∧ index ∈ attesters)
    (fun attestation => attestation.data.target.epoch == getCurrentEpoch state)
    (List.forall₂_same.mpr fun attestation member funds first shaped funded matched payments
        enough _ _ => by
      obtain ⟨v, honest, _, _, _, _, _, vote, bound⟩ := sent attestation member
      have ready := (each attestation member v _ _ _ _ _ honest vote bound).1
      obtain ⟨target, follows, epoch, targetLate, source, window, checked, valid⟩ := ready.sound
      have kept := follows.trans (follows_of_writes shaped)
      -- The earlier steps write no field that the committees read.
      have unchanged : getAttestingIndices first attestation =
          getAttestingIndices state attestation := by
        obtain ⟨_, _, _, _, rfl⟩ := shaped
        apply getAttestingIndices_eq_of_eq <;> rfl
      obtain ⟨_, _, _, _, rfl⟩ := shaped
      obtain ⟨middle, processed, flags⟩ := vote_passes electra parentBlock.slot kept ring roots
        wide slotRoom increment scaled funded matched enough epoch targetLate ready.slotEpoch
        source window ready.delay ready.past checked valid ready.payload payments
        ⟨p, turn, registered⟩
      refine ⟨middle, processed, fun index ⟨attesters, read, inside⟩ => ?_⟩
      exact flags attesters (unchanged.trans read) ready.root index inside)
    state 0 (.refl state) [] rfl (by simpa using holds) participation paid
    (by simpa using room)
  refine ⟨after, folded, fun attestation member v _ _ _ _ _ honest vote bound => ?_⟩
  exact flagged attestation member v (each attestation member v _ _ _ _ _ honest vote bound).2

/-! ## Honest votes in a block

[EIP-7549] lets committees share an entry, and [EIP-7045] allows inclusion through the next epoch.

From Gloas, [EIP-7732] processes the parent payload first and uses index zero for a same-slot vote.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
[EIP-7045]: https://eips.ethereum.org/EIPS/eip-7045#consensus-layer
[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/

open Networking.Gossip Networking.Gossip.ValidationResult

/-- A minimum cover of honest vote data passes after slashings, unless two stores collide. -/
theorem Execution.foldlM_processAttestation_of_honest_cover
    -- All honest nodes run the handlers with BLS checks.
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {anchor : Store preset fork} {last : ℕ}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The anchor state and block give the initial store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block and state have the same slot.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot starts an epoch.
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each honest node starts from this store.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- Held blocks have nonzero state roots through the horizon.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    {inclusion parentBlock : BeaconBlock preset fork} {k : ℕ}
    -- The proposer is honest and acts by the horizon.
    (proposer : inclusion.proposerIndex ∈ J) (kBound : (e.world k).time ≤ last)
    {parent advanced input proposersDone first : BeaconState preset fork}
    {engine : ExecutionEngine preset fork}
    -- The proposer holds the parent.
    (parentFound : ((e.world k).state inclusion.proposerIndex).blocks[inclusion.parentRoot]? =
      some parentBlock)
    -- The parent differs from the anchor.
    (notAnchor : parentBlock ≠ anchorBlock)
    -- The proposer holds the parent's state.
    (parentHeld : ((e.world k).state inclusion.proposerIndex).blockStates[inclusion.parentRoot]? =
      some parent)
    -- The slots up to the inclusion slot advance that state.
    (slotsOk : processSlots config .bls parent inclusion.slot = .ok advanced)
    -- The steps before the operations succeed, from Gloas starting with the parent payload.
    (started : OperationsInput config .bls engine advanced inclusion input)
    -- Proposer slashings run first.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config .bls) input = .ok proposersDone)
    -- Attester slashings give the state at the start of the attestation list.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config .bls) proposersDone = .ok first)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {gossipStore : SignedAggregateAndProof preset fork → Store preset fork}
    -- Each selected aggregate passed gossip at a store built from the same anchor.
    (accepted : ∀ signed ∈ signedAggregates,
      Store.ForwardReachableWith config .bls anchorState anchorBlock (gossipStore signed) ∧
      ∃ (seen : Seen) (statuses : PayloadStatuses) (currentTimeMs : UInt64),
        validateAggregateAndProof config .bls seen (gossipStore signed) statuses signed
          currentTimeMs = .ok .accept)
    -- The block covers the selected aggregates in the proposer's view.
    (covers : CoversPool first ((e.world k).view inclusion.proposerIndex)
      (signedAggregates.map (·.message.aggregate)) inclusion.body.attestations)
    -- Each distinct value of the full data takes one entry.
    (minimum : inclusion.body.attestations.data.size =
      ((signedAggregates.map (·.message.aggregate)).map (·.data)).dedup.length)
    -- One honest duty vote with checked committees witnesses each distinct value.
    (sent : ∀ data ∈ (signedAggregates.map (·.message.aggregate)).map (·.data),
      ∃ v ∈ J, ∃ duty committee time n a indexed,
        VoteAt e v duty committee time n a indexed ∧ (e.world n).time ≤ last ∧
        VoteCommittees (config := config) (checks := .bls) ((e.world n).state v) a ∧
        a.data = data)
    -- The proposer holds the voted block and builds on a chain through the target.
    (known : ∀ data ∈ (signedAggregates.map (·.message.aggregate)).map (·.data),
      data.beaconBlockRoot ∈ ((e.world k).state inclusion.proposerIndex).blocks ∧
      ((e.world k).state inclusion.proposerIndex).getCheckpointBlock inclusion.parentRoot
        data.target.epoch = .ok data.target.root)
    -- From Gloas, if a vote has a nonzero payload index, the anchor keeps the transition invariant.
    (invariant : ∀ data ∈ (signedAggregates.map (·.message.aggregate)).map (·.data),
      .glamsterdam ≤ fork → data.index ≠ 0 → Invariant anchorState)
    -- The target is past epoch 1, and the block is after the inclusion delay and within one epoch.
    (timely : ∀ data ∈ (signedAggregates.map (·.message.aggregate)).map (·.data),
      GENESIS_EPOCH + 1 < data.target.epoch ∧ data.slot.toNat < inclusion.slot.toNat ∧
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ inclusion.slot.toNat ∧
      (computeEpochAtSlot preset inclusion.slot).toNat ≤ data.target.epoch.toNat + 1)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The preset allows fewer than 2^24 committees per epoch.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The shuffle uses at least one round.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Activity is fixed as far ahead as the seed.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas it covers two epochs.
    (wide : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the buffer length fits.
    (slotRoom : inclusion.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Its product with the reward factor fits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state after slashings meets the budget and the score bound.
    {budget scoreBound : Nat} (holds : WithinBudget budget scoreBound first)
    -- Each participation list has one byte per validator.
    (participation : ParticipationMatches first)
    -- From Gloas the pending payments have room for the voters.
    (paid : PaymentRoom first)
    -- The proposer lookup after slashings gives a registered validator.
    (registered : ∃ index, getBeaconProposerIndex first = .ok index ∧
      index.toNat < first.validators.data.size)
    -- The budget leaves room for one proposer share per entry and all validator rewards.
    (room : budget + inclusion.body.attestations.data.size * (first.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        first.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) :
    -- The block's attestations run in order with the parent slot from before the header update.
    (∃ after, inclusion.body.attestations.data.toList.foldlM
      (processAttestation config .bls · advanced.latestBlockHeader.slot ·) first = .ok after ∧
      -- Each input has a list of signers at the start of the fold.
      ∀ a ∈ signedAggregates.map (·.message.aggregate),
        ∃ indices, getAttestingIndices first a = .ok indices ∧
          -- All those signers have the target flag for the vote's epoch after the last entry.
          ∀ index ∈ indices, TargetFlagAt (recentParticipation after
            (Nat.le_trans (by decide) electra) (a.data.target.epoch == getCurrentEpoch first))
            index.toNat) ∨
    -- Or two honest stores disagree at one root.
    HonestCollision (e := e) last ∨
    -- Or a gossip store and the proposer's store disagree at one root.
    ∃ signed ∈ signedAggregates, ∃ root collision, Store.findBlockCollision (gossipStore signed)
      ((e.world k).state inclusion.proposerIndex) [root] = some collision := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr (.inl collision)
  let p := inclusion.proposerIndex
  have forward := e.forwardReachableWith
    (fun u hu => (start u hu).symm ▸ Store.ForwardReachableWith.anchor anchored)
  have reached := forward k p proposer
  have slot := (processSlots_slot slotsOk).2
  have advancedOk := lookaheadState_eq_ok_iff.mpr (.inl ⟨(processSlots_slot slotsOk).1, slotsOk⟩)
  -- Parent processing and both slashing lists keep the slot, checkpoints and root history.
  have frame := ((frame_operationsInput started).trans
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) proposers)).trans
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok) slashings)
  have each : ∀ data ∈ (signedAggregates.map (·.message.aggregate)).map (·.data),
      ((e.world k).state p).VoteInclusionConditions config anchorState first
        inclusion.parentRoot data ∧
      getBlockRoot first data.target.epoch = .ok data.target.root := by
    intro data member
    obtain ⟨v, honest, duty, committee, time, n, a, indexed, vote, bound, checked, rfl⟩ :=
      sent data member
    obtain ⟨held, walk⟩ := known a.data member
    obtain ⟨late, past, delay, window⟩ := timely a.data member
    rw [← slot] at past delay window
    obtain ⟨ready, _⟩ := ready_of_vote electra anchored anchorSlot anchorAtBoundary start agree
      nonzero roots proposer kBound parentFound notAnchor parentHeld advancedOk
      (by rwa [slot]) honest vote bound checked walk late window delay past ring
    obtain ⟨target, follows, epoch, startedAt, source, recent, _⟩ := ready.sound
    obtain ⟨epochs, justified⟩ := follows.recent_source epoch startedAt source recent
    obtain ⟨current, previous⟩ := frame.toFrame.epochs
    -- The voter advanced the held head to make its vote.
    obtain ⟨_, block, headState, voterState, _, found, stored, voterOk, made⟩ := vote.honestData
    obtain ⟨index, _, dataSlot, dataHead, _⟩ := getAttestationData_eq_ok_iff.mp made
    have headStored := Store.blockState_ok_iff.mp stored
    have earlier : headState.slot ≤ voterState.slot := by
      rcases lookaheadState_eq_ok_iff.mp voterOk with ⟨_, slots⟩ | ⟨_, rfl⟩
      · rw [(processSlots_slot slots).2]
        exact UInt64.le_of_lt (processSlots_slot slots).1
      · exact UInt64.le_refl _
    refine ⟨{
      anchor := invariant _ member
      anchorRoot := fun _ _ => anchorState_hash_nonzero anchored start nonzero proposer kBound
      afterAnchor := ?_
      votedHeld := held
      parentTarget := walk
      voteInRing := ?_
      blockInRing := ?_
      recent := by rwa [current, previous]
      early := by rwa [frame.slot]
      past := by rwa [frame.slot]
      source := by rwa [current, frame.currentJustified, frame.previousJustified]
    }, ?_⟩
    · -- A nonzero index rules out a head at the vote slot.
      intro _ nonzeroIndex
      have voter := (forward n v honest).reachable
      have headSlot := voter.blockState_slot_eq anchorSlot found headStored
      have low := voter.anchorSlot_le_of_blockState headStored
      rw [dataSlot]
      apply UInt64.lt_of_le_of_ne (UInt64.le_trans low earlier)
      intro equal
      exact nonzeroIndex (eq_zero_of_attestationDataIndex_of_eq electra index
        (headSlot.symm.trans (UInt64.le_antisymm earlier (equal ▸ low))))
    · -- Advancing the voted head to the target boundary cannot pass the vote slot.
      intro state read
      obtain ⟨base, boundary, baseFound, boundaryOk, advancedHead⟩ :=
        Store.blockStateAtEpoch_eq_ok_iff.mp read
      rw [dataHead] at baseFound
      have same := e.blockStates_eq anchored (start v honest) (start p proposer)
        (agree v honest p proposer n k bound kBound) headStored baseFound
      have le : state.slot ≤ a.data.slot := by
        rcases lookaheadState_eq_ok_iff.mp advancedHead with ⟨_, slots⟩ | ⟨_, rfl⟩
        · rw [(processSlots_slot slots).2]
          exact computeStartSlotAtEpoch_le_of_epoch_le boundaryOk (by rw [ready.slotEpoch])
        · rw [← same, dataSlot]
          exact earlier
      have limit := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp le)
      rw [← ready.slotEpoch] at limit
      unfold getCurrentEpoch
      omega
    · -- The block itself is at most one epoch later.
      rw [current]
      unfold getCurrentEpoch
      omega
    · obtain ⟨boundary, computed, read⟩ := getBlockRoot_ok_iff.mp ready.root
      exact getBlockRoot_ok_iff.mpr ⟨boundary, computed,
        (getBlockRootAtSlot_congr frame.slot frame.blockRoots boundary).trans read⟩
  -- A single witness per data value suffices for every committee in its group.
  have result := reached.foldlM_processAttestation_of_coversPool electra
    (gossipStore := gossipStore) (UInt64.le_of_eq anchorSlot) accepted parentHeld slotsOk
    started proposers slashings covers minimum small shuffles lookahead
    (fun data member => (each data member).1) roots wide (by rwa [frame.slot, slot])
    increment scaled holds participation paid registered room
  rcases result with ⟨after, folded, flags⟩ | collision
  · refine .inl ⟨after, folded, fun a member => ?_⟩
    obtain ⟨indices, read, flagged⟩ := flags a member
    exact ⟨indices, read, flagged (each a.data (List.mem_map_of_mem member)).2⟩
  · exact .inr (.inr collision)

end EthLib.Consensus.Models.Network
