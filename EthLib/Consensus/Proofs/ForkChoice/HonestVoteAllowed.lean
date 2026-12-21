module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoice.Ghost
public import EthLib.Consensus.Proofs.SlashingProtection
public import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.RealizedJustification
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.UnrealizedCheckpoints
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: the slashable clause of the honest signing rule allows the vote of the store

An honest validator signs the vote that the head of its store gives.

The rule's last clause asks that no vote of the validator in its view is slashable with it.

It takes four conditions that a caller meets:
- the attestation deadline falls inside the slot;
- the clock of the store shows the time of the event;
- the head of the store is a viable leaf;
- the view holds no other vote of the validator for the slot.

It takes one assumption that can fail in reachable executions:
- each source of the validator's votes in its view is at most the justified epoch of the store.

Outside an anchor head after the genesis epoch, a reachable store meets the voting-source bound.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- A later vote is not slashable with an earlier one if its source passes the viable-leaf test. -/
theorem isSlashableAttestationData_eq_false_of_justified {old new : AttestationData}
    {after current voting : Epoch}
    -- The earlier source is at most the justified epoch `after`.
    (oldBelow : old.source.epoch ≤ after)
    -- The earlier source is before its target, or at the genesis epoch.
    (oldSettled : old.source.epoch.toNat + 1 ≤ old.target.epoch.toNat ∨ old.source.epoch.toNat = 0)
    -- The earlier target is before the later target.
    (targets : old.target.epoch < new.target.epoch)
    -- The later target is at most the current epoch `current`.
    (currentLe : new.target.epoch ≤ current)
    -- The epoch `voting` is the justified one, within two epochs of now, or `after` is genesis.
    (allowed : after = GENESIS_EPOCH ∨ voting = after ∨ current.toNat ≤ voting.toNat + 2)
    -- The later source is at least that epoch.
    (votingLe : voting ≤ new.source.epoch) :
    -- The earlier vote is not slashable with the later one, in either order.
    isSlashableAttestationData old new = false ∧ isSlashableAttestationData new old = false := by
  refine isSlashableAttestationData_eq_false_of_le_of_lt (UInt64.le_iff_toNat_le.mpr ?_) targets
  have below := UInt64.le_iff_toNat_le.mp oldBelow
  have lt := UInt64.lt_iff_toNat_lt.mp targets
  have le := UInt64.le_iff_toNat_le.mp currentLe
  have atLeast := UInt64.le_iff_toNat_le.mp votingLe
  rcases allowed with genesis | same | near
  · have : after.toNat = 0 := by rw [genesis]; rfl
    omega
  · rw [same] at atLeast
    omega
  · omega

namespace Models.Network

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- The source of an honest vote is before its target, or at the genesis epoch.

The store must be reachable from a sound anchor. -/
theorem HonestVoteData.source_settled {store : Store preset fork}
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState) {slot : Slot} {committeeIndex : CommitteeIndex}
    {data : AttestationData}
    (honest : HonestVoteData config checks store slot committeeIndex data) :
    data.source.epoch.toNat + 1 ≤ data.target.epoch.toNat ∨ data.source.epoch.toNat = 0 := by
  obtain ⟨head, block, headState, state, -, -, stateOk, advanced, made⟩ := honest
  have headHolds : Invariant headState :=
    (forward.reachable.ordered sound).2 (Store.blockState_ok_iff.mp stateOk)
  -- The state of the vote is the head state, advanced to the slot when it is older.
  have holds : Invariant state := by
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, advanced⟩ | ⟨-, rfl⟩
    · exact (processSlots_invariant headHolds advanced).1
    · exact headHolds
  obtain ⟨-, -, -, -, source, epoch⟩ := getAttestationData_eq_ok_iff.mp made
  have settled := UInt64.le_iff_toNat_le.mp holds.settled
  rw [getPreviousEpoch_toNat] at settled
  rw [source, epoch]
  omega


/-- Advancing to a later epoch never lowers the justified epoch below the justification step. -/
private theorem pulled_le_of_processSlots {config : Config} {checks : SignatureChecks}
    {state tip after : BeaconState preset fork} {slot : Slot}
    -- The block roots of the history cover at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The state satisfies the invariant.
    (holds : Invariant state)
    -- Running justification and finalization produces `tip`.
    (pulled : processJustificationAndFinalization state = .ok tip)
    -- The target slot lies in a later epoch than `state`.
    (later : getCurrentEpoch state < computeEpochAtSlot preset slot)
    -- Advancing `state` to `slot` yields `after`.
    (advanced : processSlots config checks state slot = .ok after) :
    -- The advanced state keeps at least the justified epoch of `tip`.
    tip.currentJustifiedCheckpoint.epoch ≤ after.currentJustifiedCheckpoint.epoch := by
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at laterNat
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
    · rw [zero, Nat.div_zero, Nat.div_zero] at laterNat
      omega
    · exact pos
  have slotBound := slot.toNat_lt
  have mulLe : (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right _ laterNat) (Nat.div_mul_le_self _ _)
  have below : state.slot.toNat < (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat := by
    have split := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have small := Nat.mod_lt state.slot.toNat positive
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have quotient := Nat.div_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have epochNat : (getCurrentEpoch state + 1).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨next, startOk⟩ : ∃ next,
      computeStartSlotAtEpoch preset (getCurrentEpoch state + 1) = .ok next :=
    ⟨_, Uint64.mulChecked_of_lt (by rw [epochNat]; omega)⟩
  have nextNat : next.toNat = (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat := by
    rw [(computeStartSlotAtEpoch_ok_iff.mp startOk).2, epochNat]
  have low : state.slot < next := UInt64.lt_iff_toNat_lt.mpr (by omega)
  rcases Nat.lt_or_ge next.toNat slot.toNat with high | atEnd
  · obtain ⟨mid, midOk, restOk⟩ :=
      processSlots_split low (UInt64.lt_iff_toNat_lt.mpr high) advanced
    rw [← (processSlots_checkpoints_eq_of_justification window pulled startOk midOk).1]
    exact processSlots_currentJustified_mono (processSlots_invariant holds midOk).1 restOk
  · have same : next = slot := UInt64.toNat_inj.mp (by omega)
    subst same
    rw [(processSlots_checkpoints_eq_of_justification window pulled startOk advanced).1]
    exact UInt64.le_refl _

/-- In a reachable store, the voting source of the head is at most the source of the honest vote.

This holds outside the case where the head state is an anchor state after the genesis epoch. -/
theorem HonestVoteData.getVotingSource_le {store : Store preset fork}
    -- The store is reachable from a sound anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    -- The block roots of the history cover at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The store is at `slot` and its honest vote is `data`.
    {slot : Slot} (slotOk : store.getCurrentSlot config = .ok slot)
    {committeeIndex : CommitteeIndex} {data : AttestationData}
    (honestData : HonestVoteData config checks store slot committeeIndex data)
    -- The head of the store is `head`.
    {head : ForkChoiceNode} (headOk : store.getHead config = .ok head)
    -- Either the anchor is at genesis, or the head state is not the anchor state.
    (notAnchor : getCurrentEpoch anchorState = GENESIS_EPOCH ∨
      store.blockStates[head.root]? ≠ some anchorState) :
    -- The head has a voting source whose epoch is at most the vote source epoch.
    ∃ source, store.getVotingSource config head.root = .ok source ∧
      source.epoch ≤ data.source.epoch := by
  obtain ⟨head', block, headState, state, headOk', found, stateOk, advanced, made⟩ := honestData
  rw [headOk, Except.ok.injEq] at headOk'
  subst headOk'
  have held : store.blockStates[head.root]? = some headState := Store.blockState_ok_iff.mp stateOk
  have holds : Invariant headState := (reachable.ordered sound).2 held
  have dataSource : data.source = state.currentJustifiedCheckpoint :=
    (getAttestationData_eq_ok_iff.mp made).2.2.2.2.1
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := by
    unfold Store.getCurrentStoreEpoch
    rw [slotOk]
    rfl
  have blockOk : store.block head.root = .ok block := Store.block_ok_iff.mpr found
  by_cases earlier : computeEpochAtSlot preset block.slot < computeEpochAtSlot preset slot
  · -- A head block of an earlier epoch uses its unrealized justification as voting source.
    have known : store.blocks.contains head.root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl
    obtain ⟨checkpoint, entry⟩ := Option.isSome_iff_exists.mp
      (reachable.unrealizedJustification_isSome known)
    have votingOk : store.getVotingSource config head.root = .ok checkpoint := by
      unfold Store.getVotingSource
      rw [blockOk, ok_bind, epochOk, ok_bind]
      show (if computeEpochAtSlot preset block.slot < computeEpochAtSlot preset slot then _
        else _) = _
      rw [ite_eq_left earlier, entry]
      rfl
    refine ⟨checkpoint, votingOk, ?_⟩
    -- The head state sits in an earlier epoch than the vote slot.
    have stateEarlier : getCurrentEpoch headState < computeEpochAtSlot preset slot := by
      obtain ⟨kept, keptFound, isAnchor, fromParent⟩ := reachable.blockStatesFromParents found
      rw [held, Option.some.injEq] at keptFound
      subst keptFound
      by_cases anchorHead : block = anchorBlock
      · have isAnchorState := isAnchor anchorHead
        rcases notAnchor with genesis | other
        · rw [isAnchorState, genesis]
          exact UInt64.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) earlier
        · rw [isAnchorState] at held
          exact absurd held other
      · obtain ⟨_, _, _, _, -, message, -, transition⟩ := fromParent anchorHead
        unfold getCurrentEpoch
        rw [(stateTransition_slot transition).2, message]
        exact earlier
    have stateLater : headState.slot < slot := by
      refine UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le fun le => ?_)
      have epochs := UInt64.lt_iff_toNat_lt.mp stateEarlier
      simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at epochs
      have := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) le
      omega
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, stepped⟩ | ⟨atOrAfter, -⟩
    · rcases reachable.unrealizedJustification_origin entry with ⟨epochEq, anchorHeld⟩ |
          ⟨pre, tip, preHeld, pulled, checkpointEq⟩
      · rcases notAnchor with genesis | other
        · rw [epochEq, genesis]
          exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
        · exact absurd anchorHeld other
      · rw [held, Option.some.injEq] at preHeld
        subst preHeld
        rw [checkpointEq, dataSource]
        exact pulled_le_of_processSlots window holds pulled stateEarlier stepped
    · exact absurd atOrAfter (UInt64.not_le.mpr stateLater)
  · -- A head block of the current epoch uses the justified checkpoint of its own state.
    have votingOk : store.getVotingSource config head.root =
        .ok headState.currentJustifiedCheckpoint := by
      unfold Store.getVotingSource
      rw [blockOk, ok_bind, epochOk, ok_bind]
      show (if computeEpochAtSlot preset block.slot < computeEpochAtSlot preset slot then _
        else _) = _
      rw [ite_eq_right earlier, held]
      rfl
    refine ⟨_, votingOk, ?_⟩
    rw [dataSource]
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, stepped⟩ | ⟨-, rfl⟩
    · exact processSlots_currentJustified_mono holds stepped
    · exact UInt64.le_refl _

/-- **The honest vote of a store passes the slashable check of the honest signing rule.** -/
theorem Execution.notSlashable_of_viableHead {anchor : Store preset fork}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The attestation deadline is a time `due` into the slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- Condition: the deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {n : ℕ} {committeeIndex : CommitteeIndex}
    {data : AttestationData}
    -- The vote `data` is for the slot where `v` sits in the committee `committeeIndex`.
    (assigned : assignment.committee v data.slot = some committeeIndex)
    -- The time of event `n` is the attestation deadline of the slot of the vote.
    (deadline : IsAttestationDeadline fork config genesisTimeMs data.slot (e.world n).time)
    -- The store of `v` there has the genesis time `genesisTimeMs`.
    (genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs)
    -- Condition: the store's clock shows the event's time, the one part of being up to date needed.
    (clock : ((e.world n).state v).timeMs.toNat = (e.world n).time)
    -- The vote is the one that the store's head gives for the slot and the committee.
    (honestData : HonestVoteData config checks ((e.world n).state v) data.slot committeeIndex
      data)
    -- Condition: the head of the store is a viable leaf.
    (viable : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isViableLeaf config head = .ok true)
    -- The block roots of the history cover at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Either the anchor is at genesis, or the head state is not the anchor state.
    (notAnchor : ∀ head, ((e.world n).state v).getHead config = .ok head →
      getCurrentEpoch anchorState = GENESIS_EPOCH ∨
        ((e.world n).state v).blockStates[head.root]? ≠ some anchorState)
    -- Assumption, which can fail when a head state's advance justifies an epoch not pulled up.
    (sourceBound : ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState
      anchorBlock m, y.1 = v →
      -- Each vote of `v` in its view has a source at most the justified epoch of the store.
      y.2.source.epoch ≤ ((e.world n).state v).justifiedCheckpoint.epoch)
    -- Condition: the view holds no other vote of `v` for the slot.
    (alone : ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = v → y.2.slot = data.slot → y.2 = data) :
    -- Take each vote `y` in a message `m` of the view of `v`.
    ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState anchorBlock m,
      -- A vote of `v` is not slashable with the new vote in this order.
      y.1 = v → isSlashableAttestationData y.2 data = false ∧
        -- Nor in the other order.
        isSlashableAttestationData data y.2 = false := by
  intro m inView y signed ofV
  by_cases sameSlot : y.2.slot = data.slot
  · rw [alone m inView y signed ofV sameSlot]
    exact ⟨isSlashableAttestationData_self _, isSlashableAttestationData_self _⟩
  have signedV : (v, y.2) ∈ statements config checks anchorState anchorBlock m := by
    rwa [← ofV]
  -- `MaySign` allowed the earlier vote at an earlier event.
  obtain ⟨k, before, oldIndex, oldAssigned, oldDeadline, oldGenesis, oldUpToDate, oldData, -⟩ :=
    e.exists_maySign_of_signed (e.view_subset_sent n v inView) signedV honest
  have forwardAll := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  -- Each store is in the slot of its vote.
  have nowSlot := getCurrentSlot_of_attestationDeadline genesis clock deadline dueOk inSlot
  have oldSlot := getCurrentSlot_of_attestationDeadline oldGenesis oldUpToDate.1 oldDeadline
    dueOk inSlot
  obtain ⟨_, _, _, _, -, -, -, -, newMade⟩ := id honestData
  obtain ⟨_, _, _, _, -, -, -, -, oldMade⟩ := id oldData
  have oldSettled := HonestVoteData.source_settled (forwardAll k v honest) sound oldData
  -- The earlier slot is before the later one, and in an earlier epoch.
  have slotLe : y.2.slot ≤ data.slot := by
    have clockLe : ((e.world k).state v).timeMs ≤ ((e.world n).state v).timeMs :=
      UInt64.le_iff_toNat_le.mpr
        (by rw [oldUpToDate.1, clock]; exact e.monotone_time (Nat.le_of_lt before))
    have oldRead := mapError_ok_iff.mp oldSlot
    have nowRead := mapError_ok_iff.mp nowSlot
    rw [oldGenesis] at oldRead
    rw [genesis] at nowRead
    exact computeSlotAtTimeMs_mono clockLe oldRead nowRead
  have slotLt : y.2.slot.toNat < data.slot.toNat :=
    Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp slotLe) fun same => sameSlot
      (UInt64.toNat_inj.mp same)
  have epochNe : computeEpochAtSlot preset y.2.slot ≠ computeEpochAtSlot preset data.slot :=
    fun same => sameSlot (assignment.once v _ _ _ _ oldAssigned assigned same)
  have epochLe := epoch_le_of_slot_le (preset := preset) _ _ (Nat.le_of_lt slotLt)
  have newTarget := target_epoch_eq_of_getAttestationData newMade
  have targets : y.2.target.epoch < data.target.epoch := by
    rw [target_epoch_eq_of_getAttestationData oldMade, newTarget]
    exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne epochLe fun same =>
      epochNe (UInt64.toNat_inj.mp same))
  -- The later source is at least an epoch that a viable leaf allows.
  obtain ⟨head, -, -, -, headOk, -⟩ := id honestData
  obtain ⟨newSource, newSourceOk, newEpoch⟩ :=
    honestData.getVotingSource_le (forwardAll n v honest).reachable sound window nowSlot
      headOk (notAnchor head headOk)
  have nowEpoch : ((e.world n).state v).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset data.slot) := by
    simp [Store.getCurrentStoreEpoch, nowSlot, bind, Except.bind, pure, Except.pure]
  have allowed := Store.isViableLeaf_justified (viable head headOk) newSourceOk nowEpoch
  exact isSlashableAttestationData_eq_false_of_justified (sourceBound m inView y signed ofV)
    oldSettled targets (UInt64.le_of_eq newTarget) allowed newEpoch

end Models.Network

end EthLib.Consensus
