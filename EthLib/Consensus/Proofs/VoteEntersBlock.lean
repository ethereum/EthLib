module

public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.HonestAttestationList
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.Participation
import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept
import EthLib.Consensus.Proofs.Transition.SigningContextKept
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: honest votes enter a proposer block across nodes

From Electra, honest duty votes whose target lies on the proposer chain enter the proposer block.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Inside an epoch a slot keeps both justified checkpoints; past it the current one is previous. -/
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

/-- A checked vote passes in each later state through the next epoch and sets the target flag. -/
private theorem vote_passes {budget scoreBound : Nat}
    -- Hypothesis `electra`.
    (electra : .pectra ≤ fork) 
    {target other : BeaconState preset fork} {attestation : Attestation preset fork}
    -- Hypothesis `parentSlot`.
    (parentSlot : Slot) (follows : Follows target other)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Hypothesis `roots`.
    (roots : preset.RootsReachPreviousEpoch)
    -- The root buffer covers at least two epochs.
    (wide : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Hypothesis `slotRoom`.
    (slotRoom : other.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The effective balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The product of effective balance increment and base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the reward budget and its participation lists match the registry.
    (holds : WithinBudget budget scoreBound other) (participation : ParticipationMatches other)
    -- The reward budget leaves 64-bit room for all votes and the block.
    (room : budget + other.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The state of the target is in the target epoch, past the first two.
    (epoch : attestation.data.target.epoch = getCurrentEpoch target)
    -- Hypothesis `late`.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch target)
    -- Hypothesis `slotEpoch`.
    (slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- Hypothesis `source`.
    (source : attestation.data.source = target.currentJustifiedCheckpoint)
    -- Hypothesis `window`.
    (window : (getCurrentEpoch other).toNat ≤ (getCurrentEpoch target).toNat + 1)
    -- Hypothesis `delay`.
    (delay : attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
      other.slot.toNat)
    -- Hypothesis `past`.
    (past : attestation.data.slot.toNat < other.slot.toNat)
    -- Hypothesis `committees`.
    (committees : checkAttestationCommittees target attestation = .ok ())
    -- Hypothesis `valid`.
    (valid : ∃ indexed, getIndexedAttestation target attestation
         = .ok indexed ∧
      isValidIndexedAttestation config checks target indexed = .ok true)
    -- Hypothesis `payload`.
    (payload : .glamsterdam ≤ fork →
      isAttestationSameSlot other attestation.data = .ok true → attestation.data.index = 0)
    -- Hypothesis `paid`.
    (paid : PaymentRoom other)
    -- Hypothesis `proposer`.
    (proposer : ∃ index, getBeaconProposerIndex other = .ok index ∧
      index.toNat < other.validators.data.size) :
    -- Conclusion holds.
    ∃ after, processAttestation config checks other parentSlot attestation = .ok after ∧
      -- Conclusion holds.
      ∀ attesters, getAttestingIndices other attestation = .ok attesters →
        getBlockRoot other attestation.data.target.epoch = .ok attestation.data.target.root →
        -- Conclusion holds.
        ∀ attester ∈ attesters, TargetFlagAt
          (recentParticipation after (Nat.le_trans (by decide) electra)
            (attestation.data.target.epoch == getCurrentEpoch other)) attester.toNat := by
  have low := UInt64.le_iff_toNat_le.mp follows.run.later
  have lateNat := UInt64.lt_iff_toNat_lt.mp late
  have epochNat := congrArg UInt64.toNat epoch
  have slotNat := congrArg UInt64.toNat (slotEpoch.symm.trans epoch)
  have fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch target := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := (computeEpochAtSlot preset attestation.data.slot).toNat_lt
    omega
  obtain ⟨checked, indexedOk⟩ := (RunKept.refl target).attestationChecks electra
    follows.run (.refl target) follows.context (by omega) fixed (by omega) (by omega) slotEpoch
    committees valid
  have previousNat := getPreviousEpoch_toNat other
  have recent : attestation.data.target.epoch = getPreviousEpoch other ∨
      attestation.data.target.epoch = getCurrentEpoch other := by
    by_cases same : getCurrentEpoch other = getCurrentEpoch target
    · exact .inr (epoch.trans same.symm)
    · have differ : (getCurrentEpoch other).toNat ≠ (getCurrentEpoch target).toNat :=
        fun h => same (UInt64.toNat_inj.mp h)
      exact .inl (UInt64.toNat_inj.mp (by omega))
  have sourceOk : attestation.data.source =
      if attestation.data.target.epoch = getCurrentEpoch other then
        other.currentJustifiedCheckpoint else other.previousJustifiedCheckpoint := by
    by_cases same : attestation.data.target.epoch = getCurrentEpoch other
    · rw [ite_eq_left same, source, (follows.inside (same.symm.trans epoch)).1]
    · have differ : (getCurrentEpoch other).toNat ≠ (getCurrentEpoch target).toNat :=
        fun h => same (epoch.trans (UInt64.toNat_inj.mp h).symm)
      rw [ite_eq_right same, source, follows.next (by omega) late]
  exact processAttestation_exists_ok (Nat.le_trans (by decide) electra) parentSlot roots
    (fun _ => wide) slotRoom increment scaled holds participation room recent
    slotEpoch past delay (fun h => absurd (Nat.le_trans (by decide) electra) (Nat.not_le_of_lt h))
    checked sourceOk payload paid indexedOk proposer

private theorem follows_lookahead {state after : BeaconState preset fork} {slot : Slot}
    (computed : lookaheadState config checks state slot = .ok after) : Follows state after := by
  rcases lookaheadState_eq_ok_iff.mp computed with ⟨-, slots⟩ | ⟨-, rfl⟩
  · exact follows_slots slots
  · exact .refl _

/-- The state of a checkpoint runs on to each state that a store advances from a descendant. -/
private theorem follows_of_store {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- Hypothesis `reached`.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block sits at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot) {checkpoint : Checkpoint}
    {root : Root} {block : BeaconBlock preset fork} {start slot : Slot}
    {base target headState state : BeaconState preset fork}
    -- Hypothesis `walk`.
    (walk : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- Hypothesis `found`.
    (found : store.blocks[root]? = some block)
    -- Hypothesis `startOk`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- Hypothesis `baseFound`.
    (baseFound : store.blockStates[checkpoint.root]? = some base)
    -- Hypothesis `targetOk`.
    (targetOk : lookaheadState config checks base start = .ok target)
    -- The proposer's store holds `parentState` at `parent`.
    (stateFound : store.blockStates[root]? = some headState)
    -- Hypothesis `advanced`.
    (advanced : lookaheadState config checks headState slot = .ok state)
    -- The advanced state is at or after the checkpoint start slot.
    (after : start ≤ state.slot) : Follows target state := by
  by_cases atOrAfter : start ≤ block.slot
  · obtain ⟨boundary, boundaryOk, follows⟩ := reached.relation_of_checkpointPrefix_with Follows
      Follows.refl Follows.trans follows_transition
      (fun mid le transition => relation_of_processSlots_of_stateTransition Follows
        Follows.trans follows_slots follows_block mid le transition)
      (UInt64.le_of_eq anchorSlot) walk found startOk atOrAfter baseFound stateFound
    rw [targetOk, Except.ok.injEq] at boundaryOk
    subst boundaryOk
    exact follows.trans (follows_lookahead advanced)
  · have before := UInt64.not_le.mp atOrAfter
    have headSlot := reached.reachable.blockState_slot_eq anchorSlot found stateFound
    have rootEq : root = checkpoint.root := by
      unfold Store.getCheckpointBlock at walk
      rw [startOk] at walk
      simp only [Except.mapError, bind, Except.bind] at walk
      rw [Store.getAncestor_of_le (node := ⟨root, .pending⟩) found (UInt64.le_of_lt before)] at walk
      simpa [pure, Except.pure] using walk
    subst rootEq
    rw [stateFound] at baseFound
    simp only [Option.some.injEq] at baseFound
    subst baseFound
    have low : headState.slot < start := headSlot ▸ before
    rcases lookaheadState_eq_ok_iff.mp targetOk with ⟨-, targetSlots⟩ | ⟨le, -⟩
    swap
    · exact absurd le (UInt64.not_le.mpr low)
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, slots⟩ | ⟨-, rfl⟩
    swap
    · exact absurd after (UInt64.not_le.mpr low)
    rw [(processSlots_slot slots).2] at after
    rcases UInt64.lt_or_eq_of_le after with lt | same
    · obtain ⟨mid, midOk, rest⟩ := processSlots_split low lt slots
      rw [targetSlots, Except.ok.injEq] at midOk
      subst midOk
      exact follows_slots rest
    · subst same
      rw [targetSlots, Except.ok.injEq] at slots
      subst slots
      exact .refl _

/-- What one attestation leaves in place for the next one. -/
private structure Same (one two : BeaconState preset fork) : Prop where
  follows : Follows one two
  slot : two.slot = one.slot
  validators : two.validators = one.validators
  roots : two.blockRoots = one.blockRoots
  proposer : getBeaconProposerIndex two = getBeaconProposerIndex one

private theorem Same.refl (state : BeaconState preset fork) : Same state state :=
  ⟨.refl _, rfl, rfl, rfl, rfl⟩

private theorem Same.trans {one two three : BeaconState preset fork} (first : Same one two)
    (second : Same two three) : Same one three :=
  ⟨first.follows.trans second.follows, second.slot.trans first.slot,
    second.validators.trans first.validators, second.roots.trans first.roots,
    second.proposer.trans first.proposer⟩

private theorem same_attestation {state after : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork} (altair : .altair ≤ fork)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Same state after := by
  have frame := frame_processAttestation computed
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    apply UInt64.toNat_inj.mp
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, frame.slot]
  have shape : ∃ balances previous current payments, after = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments } := by
    rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    obtain ⟨inside, -, raised⟩ := increaseBalance_eq_ok_iff.mp run.raisedOk
    rw [run.result_writes, raised]
    simp only [setEpochParticipation_eq]
    exact ⟨_, _, _, _, rfl⟩
  have runKept : RunKept state after := by
    obtain ⟨_, _, _, _, rfl⟩ := shape
    exact ⟨UInt64.le_refl _, Nat.le_refl _, fun _ _ => rfl, .refl _ _⟩
  refine ⟨⟨runKept, .of_frame frame, fun _ => ⟨frame.currentJustified, frame.previousJustified⟩,
    fun next => absurd next (by rw [epoch]; omega)⟩, frame.slot, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨_, _, _, _, rfl⟩ := shape
    rfl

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

/-- A block takes every ready vote, and each attester ends with the target flag. -/
private theorem votes_pass {budget scoreBound : Nat}
    -- Hypothesis `electra`.
    (electra : .pectra ≤ fork) 
    {other : BeaconState preset fork} (parentSlot : Slot)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Hypothesis `roots`.
    (roots : preset.RootsReachPreviousEpoch)
    -- The root buffer covers at least two epochs.
    (wide : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Hypothesis `slotRoom`.
    (slotRoom : other.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The effective balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The product of effective balance increment and base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Hypothesis `proposer`.
    (proposer : ∃ index, getBeaconProposerIndex other = .ok index ∧
      index.toNat < other.validators.data.size) :
    -- Conclusion holds.
    ∀ {attestations : List (Attestation preset fork)} {spent : Nat}
      {first : BeaconState preset fork}, Same other first →
      WithinBudget (budget + spent * (other.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448)) scoreBound first →
      ParticipationMatches first → PaymentRoom first →
      budget + (spent + attestations.length) * (other.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448) +
          other.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 →
      (∀ attestation ∈ attestations, Ready config checks other attestation) →
      -- Conclusion holds.
      ∃ after, attestations.foldlM (processAttestation config checks · parentSlot ·) first =
          .ok after ∧ Same other after ∧
        -- Conclusion holds.
        ∀ attestation ∈ attestations, ∀ attesters,
          getAttestingIndices other attestation = .ok attesters →
          -- Conclusion holds.
          ∀ attester ∈ attesters, TargetFlagAt
            (recentParticipation after (Nat.le_trans (by decide) electra)
              (attestation.data.target.epoch == getCurrentEpoch other)) attester.toNat
  | [], _, first, same, _, _, _, _, _ => ⟨first, rfl, same, fun _ member => by simp at member⟩
  | attestation :: rest, spent, first, same, holds, participation, paid, room, ready => by
    have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
    rw [List.length_cons] at room
    have now := ready attestation (List.mem_cons_self ..)
    obtain ⟨target, follows, epoch, late, source, window, committees, valid⟩ := now.sound
    have epochEq : getCurrentEpoch first = getCurrentEpoch other := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, same.slot]
    have one : budget + spent * (other.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448) +
          other.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 := by
      have := Nat.mul_le_mul_right (other.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448) (show spent ≤ spent + (rest.length + 1) by omega)
      omega
    obtain ⟨middle, processed, flagged⟩ := vote_passes electra parentSlot
      (follows.trans same.follows) ring roots wide (by rw [same.slot]; exact slotRoom) increment
      scaled holds participation (by rw [same.validators]; exact one) epoch late now.slotEpoch
      source (by rw [epochEq]; exact window) (by rw [same.slot]; exact now.delay)
      (by rw [same.slot]; exact now.past) committees valid
      (fun gloas yes => now.payload gloas
        ((isAttestationSameSlot_congr same.slot same.roots attestation.data).symm.trans yes)) paid
      (by rw [same.proposer, same.validators]; exact proposer)
    have sameMiddle := same.trans (same_attestation altair processed)
    have positive : 0 < other.validators.data.size := by
      obtain ⟨_, -, inside⟩ := proposer
      omega
    obtain ⟨-, raised, matched⟩ := foldlM_processAttestation_withinBudget altair increment scaled
      positive (attestations := [attestation]) (after := middle) same.validators holds
      participation (by
        have := Nat.mul_le_mul_right (other.validators.data.size *
          (64 * preset.baseRewardCeiling) / 448)
          (show spent + 1 ≤ spent + (rest.length + 1) by omega)
        simp only [List.length_cons, List.length_nil, Nat.zero_add]
        omega)
      (by rw [List.foldlM_cons, processed]; rfl)
    obtain ⟨after, folded, sameAfter, others⟩ := votes_pass electra parentSlot
      ring roots wide slotRoom increment scaled proposer (attestations := rest)
      (spent := spent + 1) sameMiddle (by simpa using raised) matched
      (processAttestation_paymentRoom (by have := roots.twoSlots; omega)
        (by have := roots.reach; have := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt; omega)
        processed paid)
      (by rw [show spent + 1 + rest.length = spent + (rest.length + 1) by omega]; exact room)
      (fun vote member => ready vote (List.mem_cons_of_mem _ member))
    refine ⟨after, by rw [List.foldlM_cons, processed]; exact folded, sameAfter, ?_⟩
    intro vote member attesters read attester inside
    rcases List.mem_cons.mp member with rfl | member
    · have beforeVote := same.follows
      have readFirst : getAttestingIndices first vote = .ok attesters := by
        have low := UInt64.le_iff_toNat_le.mp follows.run.later
        have epochNat := congrArg UInt64.toNat epoch
        have slotNat := congrArg UInt64.toNat (now.slotEpoch.symm.trans epoch)
        have firstNat := congrArg UInt64.toNat epochEq
        have fixed : computeEpochAtSlot preset vote.data.slot ≤ activityFixedEpoch target := by
          rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
          have := (computeEpochAtSlot preset vote.data.slot).toNat_lt
          omega
        rw [(follows.trans same.follows).run.getAttestingIndices_eq (by omega) fixed (by omega),
          ← follows.run.getAttestingIndices_eq (by omega) fixed (by omega)]
        exact read
      have flag := flagged attesters readFirst
        (by unfold getBlockRoot getBlockRootAtSlot; rw [same.slot, same.roots]; exact now.root)
        attester inside
      rw [epochEq] at flag
      exact foldlM_processAttestation_targetFlag altair _ _ folded flag
    · exact others vote member attesters read attester inside

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An honest vote is ready for the proposer that builds on a chain with the same target. -/
private theorem ready_of_vote {anchor : Store preset fork} (electra : .pectra ≤ fork) 
    -- Hypothesis `anchored`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block sits at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block sits at the start of an epoch.
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest validator starts from that anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    -- Hypothesis `agree`.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Hypothesis `nonzero`.
    (nonzero : ∀ u ∈ J, ∀ i, (e.world i).time ≤ last → ∀ (r : Root)
      -- Hypothesis `block`.
      (block : BeaconBlock preset fork), ((e.world i).state u).blocks[r]? = some block →
        block.stateRoot ≠ Vector.replicate 32 0)
    -- Hypothesis `roots`.
    (roots : preset.RootsReachPreviousEpoch)
    -- The root buffer covers at least two epochs.
    (wide : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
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
    -- Hypothesis `slotRoom`.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The voter is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {duty : Slot} {committeeIndex : CommitteeIndex}
    {time n : ℕ} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    -- Hypothesis `vote`.
    (vote : VoteAt e v duty committeeIndex time n attestation indexed)
    -- Hypothesis `nBound`.
    (nBound : (e.world n).time ≤ last)
    -- Hypothesis `committees`.
    (committees : ∀ withTarget target,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok target →
      checkAttestationCommittees target attestation = .ok ())
    -- Hypothesis `sameTarget`.
    (sameTarget : ((e.world k).state p).getCheckpointBlock parent
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- Hypothesis `late`.
    (late : GENESIS_EPOCH + 1 < attestation.data.target.epoch)
    -- Hypothesis `window`.
    (window : (getCurrentEpoch state).toNat ≤ attestation.data.target.epoch.toNat + 1)
    -- Hypothesis `delay`.
    (delay : attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
      state.slot.toNat)
    -- Hypothesis `past`.
    (past : attestation.data.slot.toNat < state.slot.toNat)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Conclusion holds.
    Ready config checks state attestation ∧
      -- Conclusion holds.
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
      have walk := sameTarget
      unfold Store.getCheckpointBlock at walk
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
      obtain ⟨_, -, node, walked, rooted⟩ := walk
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
      have walk := sameTarget
      unfold Store.getCheckpointBlock at walk
      rw [firstOk] at walk
      simp only [Except.mapError, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
      obtain ⟨_, rfl, node, reached, rooted⟩ := walk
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
  have fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch target := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := (computeEpochAtSlot preset attestation.data.slot).toNat_lt
    omega
  refine ⟨attesters, (follows.run.getAttestingIndices_eq (by omega) fixed (by omega)).trans
    attestersOk, ?_⟩
  have alone := vote.alone
  rw [data] at alone
  simp only at alone
  rw [alone]
  exact List.mem_singleton.mpr rfl

/-- Every honest vote for the target of the proposer's chain enters the proposer's block. -/
theorem Execution.foldlM_processAttestation_of_honest_votes {anchor : Store preset fork}
    {budget scoreBound : ℕ}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) 
    -- Every honest store starts from one anchor, at the start of an epoch.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block sits at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block sits at the start of an epoch.
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest validator starts from that anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    -- No block that an honest store holds has a zero state root.
    (nonzero : ∀ u ∈ J, ∀ i, (e.world i).time ≤ last →
      ∀ (r : Root) (block : BeaconBlock preset fork),
        ((e.world i).state u).blocks[r]? = some block →
        block.stateRoot ≠ Vector.replicate 32 0)
    -- The constants of the preset, which hold on mainnet.
    (roots : preset.RootsReachPreviousEpoch)
    -- The root buffer covers at least two epochs.
    (wide : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The RANDAO mix ring exceeds the seed lookahead by more than two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The effective balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The product of effective balance increment and base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- An honest proposer `p` builds on a block `parent` of its own store, after the anchor.
    {p : ValidatorIndex} (proposer : p ∈ J) {k : ℕ} (kBound : (e.world k).time ≤ last)
    {parent : Root} {parentBlock : BeaconBlock preset fork}
    -- The proposer's store holds `parentBlock` at `parent`.
    (parentFound : ((e.world k).state p).blocks[parent]? = some parentBlock)
    -- The parent block is not the anchor block.
    (notAnchor : parentBlock ≠ anchorBlock) {parentState state : BeaconState preset fork}
    -- The proposer's store holds `parentState` at `parent`.
    (stateFound : ((e.world k).state p).blockStates[parent]? = some parentState)
    -- It advances the state of that block to its own slot, where it is the proposer.
    {slot : Slot} (advanced : lookaheadState config checks parentState slot = .ok state)
    -- The proposer index at `state` is `p`.
    (turn : getBeaconProposerIndex state = .ok p)
    -- The proposer index lies in the validator registry.
    (registered : p.toNat < state.validators.data.size)
    -- The balances of that state leave room for the rewards of the block.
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
      VoteAt e v duty committeeIndex time n attestation indexed → ∀ withTarget target,
        ((e.world n).state v).storeTargetCheckpointState config checks
          attestation.data.target = .ok withTarget →
        withTarget.checkpointState attestation.data.target = .ok target →
        checkAttestationCommittees target attestation = .ok ())
    -- The chain of the proposer passes through the target of each vote.
    (sameTarget : ∀ attestation ∈ votes, ((e.world k).state p).getCheckpointBlock parent
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- The target is past the first two epochs.
    (late : ∀ attestation ∈ votes, GENESIS_EPOCH + 1 < attestation.data.target.epoch)
    -- The block comes after the slot of the vote, by the end of the next epoch.
    (timely : ∀ attestation ∈ votes,
      attestation.data.slot.toNat < state.slot.toNat ∧
      attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
        state.slot.toNat ∧
      (getCurrentEpoch state).toNat ≤ attestation.data.target.epoch.toNat + 1) :
    -- The proposer's block takes all of the votes, one after the other.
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
      wide
      proposer kBound parentFound notAnchor stateFound advanced slotRoom honest vote bound
      (committees attestation member v honest _ _ _ _ _ vote)
      (sameTarget attestation member) (late attestation member)
      (timely attestation member).2.2 (timely attestation member).2.1
      (timely attestation member).1 ring
  obtain ⟨after, folded, -, flagged⟩ := votes_pass electra parentBlock.slot
    ring roots wide slotRoom increment scaled ⟨p, turn, registered⟩ (attestations := votes)
    (spent := 0) (.refl state) (by simpa using holds) participation paid (by simpa using room)
    (fun attestation member => by
      obtain ⟨v, honest, _, _, _, _, _, vote, bound⟩ := sent attestation member
      exact (each attestation member v _ _ _ _ _ honest vote bound).1)
  refine ⟨after, folded, fun attestation member v _ _ _ _ _ honest vote bound => ?_⟩
  obtain ⟨-, attesters, read, inside⟩ := each attestation member v _ _ _ _ _ honest vote bound
  exact flagged attestation member attesters read v inside

end EthLib.Consensus.Models.Network
