module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoice.Ghost
public import EthLib.Consensus.Proofs.ForkChoice.RealizedJustification
public import EthLib.Consensus.Proofs.SlashingProtection
public import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: the slashable clause of the honest signing rule allows the vote of the store

An honest validator signs the vote that the head of its store gives.

The rule's last clause asks that no vote of the validator in its view is slashable with it.

It holds for a viable head when each vote's source epoch is that of its head's voting source.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- A later vote whose source a viable leaf allows is not slashable with an earlier one.

The earlier source is at most the justified epoch `before`, and before its target unless zero.

Each case of the test of a viable leaf then puts it at most the later source. -/
theorem isSlashableAttestationData_eq_false_of_justified {old new : AttestationData}
    {before after current : Epoch} (oldBelow : old.source.epoch ≤ before) (advance : before ≤ after)
    -- The earlier source is before its target, or at the genesis epoch.
    (oldSettled : old.source.epoch.toNat + 1 ≤ old.target.epoch.toNat ∨ old.source.epoch.toNat = 0)
    (targets : old.target.epoch < new.target.epoch) (currentLe : new.target.epoch ≤ current)
    -- The later source is the justified one, within two epochs of now, or `after` is genesis.
    (allowed : after = GENESIS_EPOCH ∨ new.source.epoch = after ∨
      current.toNat ≤ new.source.epoch.toNat + 2) :
    isSlashableAttestationData old new = false ∧ isSlashableAttestationData new old = false := by
  refine isSlashableAttestationData_eq_false_of_le_of_lt (UInt64.le_iff_toNat_le.mpr ?_) targets
  have below := UInt64.le_iff_toNat_le.mp oldBelow
  have up := UInt64.le_iff_toNat_le.mp advance
  have lt := UInt64.lt_iff_toNat_lt.mp targets
  have le := UInt64.le_iff_toNat_le.mp currentLe
  rcases allowed with genesis | same | near
  · have : after.toNat = 0 := by rw [genesis]; rfl
    omega
  · rw [same]
    omega
  · omega

namespace Models.Network

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- An honest vote of a store in its slot targets the epoch of that slot.

Its source is before that epoch, or at the genesis epoch. -/
theorem HonestVoteData.target_and_source {store : Store preset fork}
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState) {slot : Slot} {committeeIndex : CommitteeIndex}
    {data : AttestationData} (current : store.getCurrentSlot config = .ok slot)
    (honest : HonestVoteData config checks store slot committeeIndex data) :
    data.target.epoch = computeEpochAtSlot preset slot ∧
      (data.source.epoch.toNat + 1 ≤ data.target.epoch.toNat ∨ data.source.epoch.toNat = 0) := by
  obtain ⟨head, block, headState, state, -, -, stateOk, advanced, made⟩ := honest
  have stored := Store.blockState_ok_iff.mp stateOk
  have headHolds : Invariant headState := (forward.reachable.ordered sound).2 stored
  have stateBound : headState.slot ≤ slot :=
    forward.slot_le_of_blockState_of_getCurrentSlot stored current
  -- The state of the vote is the head state, advanced to the slot when it is older.
  have atSlot := lookaheadState_slot stateBound advanced
  have holds : Invariant state := by
    unfold lookaheadState at advanced
    split at advanced
    · exact (processSlots_invariant headHolds (mapError_ok_iff.mp advanced)).1
    · cases advanced
      exact headHolds
  obtain ⟨-, -, -, -, source, epoch⟩ := getAttestationData_eq_ok_iff.mp made
  refine ⟨by rw [epoch, getCurrentEpoch, atSlot], ?_⟩
  have settled := UInt64.le_iff_toNat_le.mp holds.settled
  rw [getPreviousEpoch_toNat] at settled
  rw [source, epoch]
  omega

/-- **The honest vote of a store passes the slashable check of the honest signing rule.**

No vote of `v` in its view is slashable with the vote of the head of its store, in either order.

The premises are its own earlier votes, one vote per slot, a viable head and voting sources. -/
theorem Execution.notSlashable_of_viableHead {anchor : Store preset fork}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (sound : Invariant anchorState)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    -- The deadline falls inside the slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    (inSlot : due < config.SLOT_DURATION_MS)
    {v : ValidatorIndex} (honest : v ∈ J) {n : ℕ} {committeeIndex : CommitteeIndex}
    {data : AttestationData}
    -- The vote is for the slot of `v` in a committee, at its deadline, from the store's head.
    (assigned : assignment.committee v data.slot = some committeeIndex)
    (deadline : IsAttestationDeadline fork config genesisTimeMs data.slot (e.world n).time)
    (genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs)
    (upToDate : UpToDate config checks sources (e.world n).time ((e.world n).view v)
      ((e.world n).state v))
    (honestData : HonestVoteData config checks ((e.world n).state v) data.slot committeeIndex
      data)
    -- The head of the store is a viable leaf, not the fallback to the justified block.
    (viable : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isViableLeaf config head = .ok true)
    -- Up to this event, each vote in its store's current slot has its head's voting source epoch.
    --
    -- The roots may differ: at the anchor the voting source names the anchor block.
    (votingSource : ∀ k ≤ n, ∀ head slot index (vote : AttestationData),
      ((e.world k).state v).getHead config = .ok head →
      ((e.world k).state v).getCurrentSlot config = .ok slot →
      HonestVoteData config checks ((e.world k).state v) slot index vote →
      ∃ source, ((e.world k).state v).getVotingSource config head.root = .ok source ∧
        source.epoch = vote.source.epoch)
    -- Each vote of `v` in its view is one that `v` sent earlier under the honest signing rule.
    --
    -- An attester slashing carries votes whose signatures no store checks, so this is a premise.
    (own : ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = v → ∃ k ≤ n, MaySign config checks sources anchorState anchorBlock assignment
        genesisTimeMs v (e.world k).time ((e.world k).view v) ((e.world k).state v) y.2)
    -- The view holds no other vote of `v` for the slot.
    (alone : ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = v → y.2.slot = data.slot → y.2 = data) :
    ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = v → isSlashableAttestationData y.2 data = false ∧
        isSlashableAttestationData data y.2 = false := by
  intro m inView y signed own'
  by_cases sameSlot : y.2.slot = data.slot
  · rw [alone m inView y signed own' sameSlot]
    exact ⟨isSlashableAttestationData_self _, isSlashableAttestationData_self _⟩
  obtain ⟨k, before, oldIndex, oldAssigned, oldDeadline, oldGenesis, oldUpToDate, oldData, -⟩ :=
    own m inView y signed own'
  have forwardAll := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  -- Each store is in the slot of its vote.
  have nowSlot := getCurrentSlot_of_attestationDeadline genesis upToDate.1 deadline dueOk inSlot
  have oldSlot := getCurrentSlot_of_attestationDeadline oldGenesis oldUpToDate.1 oldDeadline
    dueOk inSlot
  obtain ⟨newTarget, -⟩ := HonestVoteData.target_and_source (forwardAll n v honest) sound nowSlot
    honestData
  obtain ⟨oldTarget, oldSettled⟩ := HonestVoteData.target_and_source (forwardAll k v honest)
    sound oldSlot oldData
  -- The earlier slot is before the later one, and in an earlier epoch.
  have slotLe : y.2.slot ≤ data.slot := e.currentSlot_le_of_time_le start honest honest
    (e.monotone_time before) upToDate oldSlot nowSlot
  have slotLt : y.2.slot.toNat < data.slot.toNat :=
    Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp slotLe) fun same => sameSlot
      (UInt64.toNat_inj.mp same)
  have epochNe : computeEpochAtSlot preset y.2.slot ≠ computeEpochAtSlot preset data.slot :=
    fun same => sameSlot (assignment.once v _ _ _ _ oldAssigned assigned same)
  have epochLe := epoch_le_of_slot_le (preset := preset) _ _ (Nat.le_of_lt slotLt)
  have targets : y.2.target.epoch < data.target.epoch := by
    rw [oldTarget, newTarget]
    exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne epochLe fun same =>
      epochNe (UInt64.toNat_inj.mp same))
  -- The earlier source is at most the justified epoch of its store, which only grows.
  have anchorLower : ∀ j, getCurrentEpoch anchorState ≤
      ((e.world j).state v).justifiedCheckpoint.epoch := fun j => by
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
    have lower := (e.checkpointsAdvance_of_le v (Nat.zero_le j)).1.epoch_le
    simp only [Execution.world_zero, World.initial, start v honest,
      anchorRun.justifiedCheckpointOk] at lower
    exact lower
  obtain ⟨oldHead, -, -, -, oldHeadOk, -⟩ := id oldData
  obtain ⟨oldSource, oldSourceOk, oldEpoch⟩ :=
    votingSource k before oldHead _ _ _ oldHeadOk oldSlot oldData
  have oldBelow := oldEpoch ▸ (forwardAll k v honest).votingSource_le_justified sound positive
    slots (anchorLower k) oldSourceOk
  have advance := (e.checkpointsAdvance_of_le v before).1.epoch_le
  -- The later source is one that a viable leaf allows.
  obtain ⟨head, -, -, -, headOk, -⟩ := id honestData
  obtain ⟨newSource, newSourceOk, newEpoch⟩ :=
    votingSource n le_rfl head _ _ _ headOk nowSlot honestData
  have nowEpoch : ((e.world n).state v).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset data.slot) := by
    simp [Store.getCurrentStoreEpoch, nowSlot, bind, Except.bind, pure, Except.pure]
  have allowed := Store.isViableLeaf_justified (viable head headOk) newSourceOk nowEpoch
  rw [newEpoch] at allowed
  exact isSlashableAttestationData_eq_false_of_justified oldBelow advance oldSettled targets
    (UInt64.le_of_eq newTarget) allowed

end Models.Network

end EthLib.Consensus
