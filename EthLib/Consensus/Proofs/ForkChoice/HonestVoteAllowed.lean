module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoice.Ghost
public import EthLib.Consensus.Proofs.SlashingProtection
public import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.ForkChoice.RealizedJustification
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
import EthLib.Consensus.Proofs.ForkChoice.UnrealizedCheckpoints
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: the slashable clause of the honest signing rule allows the vote of the store

An honest validator signs the vote that the head of its store gives.

The rule's last clause asks that no vote of the validator in its view is slashable with it.

It takes five conditions that a caller meets:
- the attestation deadline falls inside the slot;
- the clock of the store shows the time of the event;
- the head of the store is a viable leaf;
- the view holds no other vote of the validator for the slot;
- the block roots of the history cover two epochs, as both presets do.

It takes two assumptions that can fail in reachable executions:
- the anchor is at genesis, or the head state is not the anchor state;
- each source of the validator's votes in its view is at most the justified epoch of the store.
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

/-- In a reachable store, the voting source of the head is at most the source of the honest vote.

This can fail when the head state is the anchor state after the genesis epoch. -/
theorem HonestVoteData.votingSource_epoch_le_source {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The block roots of the history cover two epochs, as both presets do.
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
    -- The head has a voting source whose epoch is at most the epoch of the vote's source.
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
    · rcases reachable.unrealizedJustification_origin entry with ⟨-, epochEq, anchorHeld⟩ |
          ⟨-, pre, tip, preHeld, pulled, checkpointEq⟩
      · rcases notAnchor with genesis | other
        · rw [epochEq, genesis]
          exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
        · exact absurd anchorHeld other
      · rw [held, Option.some.injEq] at preHeld
        subst preHeld
        rw [checkpointEq, dataSource]
        exact processSlots_currentJustified_mono_of_justification window holds pulled
          stateEarlier stepped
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
    -- Condition: the block roots of the history cover two epochs, as both presets do.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Assumption, which fails while an anchor after genesis is the head.
    (notAnchor : ∀ head, ((e.world n).state v).getHead config = .ok head →
      -- The anchor is at genesis, or the head state is not the anchor state.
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
    honestData.votingSource_epoch_le_source (forwardAll n v honest).reachable sound window nowSlot
      headOk (notAnchor head headOk)
  have nowEpoch : ((e.world n).state v).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset data.slot) := by
    simp [Store.getCurrentStoreEpoch, nowSlot, bind, Except.bind, pure, Except.pure]
  have allowed := Store.isViableLeaf_justified (viable head headOk) newSourceOk nowEpoch
  exact isSlashableAttestationData_eq_false_of_justified (sourceBound m inView y signed ofV)
    oldSettled targets (UInt64.le_of_eq newTarget) allowed newEpoch

/-- A block of a store is the anchor with its state, or its state is at the block's slot. -/
private theorem blockState_anchor_or_slot {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds `block` at `root`.
    (known : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (held : store.blockStates[root]? = some state) :
    -- Either this is the anchor, or the state sits at the block's slot.
    (block = anchorBlock ∧ state = anchorState) ∨ state.slot = block.slot := by
  obtain ⟨other, otherHeld, isAnchor, made⟩ := reachable.blockStatesFromParents known
  cases held.symm.trans otherHeld
  by_cases same : block = anchorBlock
  · exact .inl ⟨by rw [same], isAnchor same⟩
  · obtain ⟨parent, checks, engine, signed, -, rfl, -, ran⟩ := made same
    exact .inr (stateTransition_slot ran).2

/-- A state advanced past its epoch reaches its pulled-up justification at the next epoch start. -/
private theorem processSlots_justified_after_cross {config : Config} {checks : SignatureChecks}
    {base state pulled : BeaconState preset fork} {slot : Slot}
    -- The starting state keeps the transition invariant.
    (holds : Invariant base)
    -- Block roots cover at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Each epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Pulling up justification on `base` yields `pulled`.
    (run : processJustificationAndFinalization base = .ok pulled)
    -- The target slot is in a later epoch than `base`.
    (later : (getCurrentEpoch base).toNat < (computeEpochAtSlot preset slot).toNat)
    -- Advancing `base` to `slot` yields `state`.
    (moved : processSlots config checks base slot = .ok state) :
    -- The pulled-up justified epoch is reached and holds in the next epoch.
    pulled.currentJustifiedCheckpoint.epoch ≤ state.currentJustifiedCheckpoint.epoch ∧
      ((computeEpochAtSlot preset slot).toNat = (getCurrentEpoch base).toNat + 1 →
        state.currentJustifiedCheckpoint = pulled.currentJustifiedCheckpoint) := by
  have room := (computeEpochAtSlot preset slot).toNat_lt
  have up : (getCurrentEpoch base + 1).toNat = (getCurrentEpoch base).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  have slotEpoch : (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have baseEpoch : (getCurrentEpoch base).toNat =
      base.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
  have reach : ((getCurrentEpoch base).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat :=
    (Nat.le_div_iff_mul_le positive).mp (by omega)
  have before : base.slot.toNat <
      ((getCurrentEpoch base).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat :=
    (Nat.div_lt_iff_lt_mul positive).mp (by omega)
  have slotRoom := slot.toNat_lt
  obtain ⟨next, nextOk⟩ : ∃ next,
      computeStartSlotAtEpoch preset (getCurrentEpoch base + 1) = .ok next := by
    refine ⟨UInt64.ofNat (((getCurrentEpoch base).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat),
      computeStartSlotAtEpoch_ok_iff.mpr ⟨?_, ?_⟩⟩
    · rw [up]; omega
    · rw [up, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]
  have nextNat := (computeStartSlotAtEpoch_ok_iff.mp nextOk).2
  rw [up] at nextNat
  by_cases exactSlot : next = slot
  · subst exactSlot
    have same := (processSlots_checkpoints_eq_of_justification window run nextOk moved).1
    exact ⟨by rw [same]; exact UInt64.le_refl _, fun _ => same⟩
  · have ne : next.toNat ≠ slot.toNat := fun same => exactSlot (UInt64.toNat_inj.mp same)
    obtain ⟨mid, midOk, restOk⟩ := processSlots_split (middle := next)
      (UInt64.lt_iff_toNat_lt.mpr (by omega)) (UInt64.lt_iff_toNat_lt.mpr (by omega)) moved
    have same := (processSlots_checkpoints_eq_of_justification window run nextOk midOk).1
    have midHolds := (processSlots_invariant holds midOk).1
    refine ⟨?_, fun one => ?_⟩
    · rw [← same]
      exact advanceSlots_currentJustified_mono midHolds (processSlots_ok_iff.mp restOk).2
    · rw [← same]
      refine processSlots_currentJustified restOk (UInt64.toNat_inj.mp ?_)
      rw [(processSlots_slot midOk).2, one, computeEpochAtSlot, UInt64.toNat_div, nextNat,
        Nat.mul_div_cancel _ positive]

/-- The source of an honest vote for a block at most one epoch old is at most the store epoch. -/
theorem HonestVoteData.source_epoch_le_justified {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is forward-reachable from the anchor.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state keeps the transition invariant and is not before its block.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Block roots cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Each epoch has at least one slot and each slot lasts a positive time.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {slot : Slot} {committeeIndex : CommitteeIndex} {data : AttestationData}
    -- The store clock is in the vote's slot.
    (current : store.getCurrentSlot config = .ok slot)
    -- The data is the honest vote built from the head of the store.
    (honest : HonestVoteData config checks store slot committeeIndex data)
    -- The voted block is from the vote's target epoch or the epoch before.
    (recent : ∀ block, store.blocks[data.beaconBlockRoot]? = some block →
      data.target.epoch.toNat ≤ (computeEpochAtSlot preset block.slot).toNat + 1) :
    -- The vote's source epoch does not exceed the store's justified epoch.
    data.source.epoch ≤ store.justifiedCheckpoint.epoch := by
  have settled := HonestVoteData.source_settled forward sound honest
  obtain ⟨head, block, base, state, -, known, baseOk, moved, made⟩ := honest
  obtain ⟨-, -, -, rootEq, source, epoch⟩ := getAttestationData_eq_ok_iff.mp made
  have held := Store.blockState_ok_iff.mp baseOk
  have reachable := forward.reachable
  have near := recent block (by rw [rootEq]; exact known)
  rw [UInt64.le_iff_toNat_le]
  rcases blockState_anchor_or_slot reachable known held with ⟨blockEq, stateEq⟩ | atSlot
  · subst blockEq stateEq
    have low := UInt64.le_iff_toNat_le.mp (UInt64.le_trans reachable.anchor_le_finalized
      (reachable.finalized_le_justified sound))
    have mono : (computeEpochAtSlot preset block.slot).toNat ≤
        (getCurrentEpoch base).toNat := by
      change _ ≤ (computeEpochAtSlot preset base.slot).toNat
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp anchorSlot)
    change data.target.epoch.toNat ≤ (computeEpochAtSlot preset block.slot).toNat + 1 at near
    omega
  · have holds : Invariant base := (reachable.ordered sound).2 held
    have baseLe := UInt64.le_iff_toNat_le.mp (reachable.justified_le_of_blockState sound held)
    rw [source]
    rcases lookaheadState_eq_ok_iff.mp moved with ⟨below, moved⟩ | ⟨-, rfl⟩
    swap
    · exact baseLe
    have stateSlot := (processSlots_slot moved).2
    have target : data.target.epoch.toNat = (computeEpochAtSlot preset slot).toNat := by
      rw [epoch, getCurrentEpoch, stateSlot]
    have baseEpoch : getCurrentEpoch base = computeEpochAtSlot preset block.slot := by
      rw [getCurrentEpoch, atSlot]
    have upward : (getCurrentEpoch base).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
      change (computeEpochAtSlot preset base.slot).toNat ≤ _
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp below))
    by_cases inside : (computeEpochAtSlot preset slot).toNat = (getCurrentEpoch base).toNat
    · rw [processSlots_currentJustified moved (UInt64.toNat_inj.mp inside)]
      exact baseLe
    · have older : (computeEpochAtSlot preset block.slot).toNat <
          (computeEpochAtSlot preset slot).toNat := by rw [← baseEpoch]; omega
      have found := reachable.unrealizedJustification_isSome (root := head.root) (by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, known]; rfl)
      obtain ⟨checkpoint, entry⟩ := Option.isSome_iff_exists.mp found
      rcases reachable.unrealizedJustification_origin entry with ⟨-, -, anchorHeld⟩ |
        ⟨_, other, pulled, otherHeld, run, -⟩
      · cases held.symm.trans anchorHeld
        have low := UInt64.le_iff_toNat_le.mp (UInt64.le_trans reachable.anchor_le_finalized
          (reachable.finalized_le_justified sound))
        rw [baseEpoch] at low
        rw [← source]
        omega
      · cases held.symm.trans otherHeld
        have same := (processSlots_justified_after_cross holds window positive run
          (by omega) moved).2 (by rw [baseEpoch] at inside upward ⊢; omega)
        rw [same]
        exact UInt64.le_iff_toNat_le.mp (forward.justified_le_of_pulledUp sound positive slots
          current known held run (UInt64.lt_iff_toNat_lt.mpr older))

/-- Slashing protection does not stop an honest validator whose earlier votes did not lag. -/
theorem Execution.maySign_of_recent_votes {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {sources : BlockSources preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {J : Set ValidatorIndex} {anchor : Store preset fork}
    -- Any execution of the honest fork-choice network model.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- The anchor store is built from `anchorState` and `anchorBlock`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest validator starts from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state keeps the transition invariant and is not before its block.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Block roots cover at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Condition: the attestation deadline is defined for `fork`.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- Condition: the attestation deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {n : ℕ} {committeeIndex : CommitteeIndex}
    {data : AttestationData}
    -- Validator `v` is assigned to `committeeIndex` in `data.slot`.
    (assigned : assignment.committee v data.slot = some committeeIndex)
    -- Event `n` is at the attestation deadline of `data.slot`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs data.slot (e.world n).time)
    -- The store of `v` uses `genesisTimeMs`.
    (genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs)
    -- The store of `v` is up to date with its view at event `n`.
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view v)
      ((e.world n).state v))
    -- The vote is built from the head of the validator's store.
    (made : HonestVoteData config checks ((e.world n).state v) data.slot committeeIndex data)
    -- Condition: that head is a viable leaf.
    (viable : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isViableLeaf config head = .ok true)
    -- Assumption: the anchor is at genesis, or the voted block state is not the anchor state.
    (pastAnchor : getCurrentEpoch anchorState = GENESIS_EPOCH ∨
      ((e.world n).state v).blockStates[data.beaconBlockRoot]? ≠ some anchorState)
    -- Assumption: each earlier vote of `v` in its view was for a block at most one epoch old.
    (recent : ∀ m ∈ (e.world n).view v,
      ∀ y ∈ statements config checks anchorState anchorBlock m, y.1 = v →
        ∀ block, ((e.world n).state v).blocks[y.2.beaconBlockRoot]? = some block →
          y.2.target.epoch.toNat ≤ (computeEpochAtSlot preset block.slot).toNat + 1) :
    -- Either `v` already voted in this slot, or the signing rule allows signing this vote.
    (∃ m ∈ (e.world n).view v, ∃ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = v ∧ y.2.slot = data.slot) ∨
    MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world n).time ((e.world n).view v) ((e.world n).state v) data := by
  by_cases voted : ∃ m ∈ (e.world n).view v,
      ∃ y ∈ statements config checks anchorState anchorBlock m, y.1 = v ∧ y.2.slot = data.slot
  · exact .inl voted
  refine .inr ⟨committeeIndex, assigned, deadline, genesis, upToDate, made, ?_⟩
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_iff_toNat_lt.mpr
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (UInt64.lt_iff_toNat_lt.mp inSlot))
  have forwardAll := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  have own : ∀ m ∈ (e.world n).view v,
      ∀ y ∈ statements config checks anchorState anchorBlock m, y.1 = v →
        ∃ k ≤ n, MaySign config checks sources anchorState anchorBlock assignment
          genesisTimeMs v (e.world k).time ((e.world k).view v) ((e.world k).state v) y.2 := by
    rintro m inView ⟨w, vote⟩ signed rfl
    obtain ⟨k, before, may⟩ :=
      e.exists_maySign_of_signed (e.view_subset_sent n _ inView) signed honest
    exact ⟨k, Nat.le_of_lt before, may⟩
  have notAnchor : ∀ head, ((e.world n).state v).getHead config = .ok head →
      getCurrentEpoch anchorState = GENESIS_EPOCH ∨
        ((e.world n).state v).blockStates[head.root]? ≠ some anchorState := by
    intro head headOk
    obtain ⟨other, _, _, _, otherOk, -, -, -, votedData⟩ := id made
    cases headOk.symm.trans otherOk
    obtain ⟨-, -, -, rootEq, -, -⟩ := getAttestationData_eq_ok_iff.mp votedData
    exact rootEq ▸ pastAnchor
  refine e.notSlashable_of_viableHead anchored start sound dueOk inSlot honest assigned deadline
    genesis upToDate.1 made viable window notAnchor ?_
    fun m inView y signed mine same => absurd ⟨m, inView, y, signed, mine, same⟩ voted
  intro m inView y signed mine
  obtain ⟨k, before, index, -, oldDeadline, oldGenesis, oldUpToDate, oldMade, -⟩ :=
    own m inView y signed mine
  have old := getCurrentSlot_of_attestationDeadline oldGenesis oldUpToDate.1 oldDeadline
    dueOk inSlot
  have thenLe := HonestVoteData.source_epoch_le_justified (forwardAll k v honest) sound anchorSlot
    window positive slots old oldMade fun block known =>
      recent m inView y signed mine block (e.blocks_of_le before known)
  exact UInt64.le_trans thenLe (CheckpointAdvances.epoch_le
    (e.checkpointsAdvance_of_le v before).1)

end Models.Network

end EthLib.Consensus
