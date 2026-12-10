module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoice.Ghost
public import EthLib.Consensus.Proofs.SlashingProtection
public import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: the slashable clause of the honest signing rule allows the vote of the store

An honest validator signs the vote that the head of its store gives.

The rule's last clause asks that no vote of the validator in its view is slashable with it.

It takes four conditions that a caller meets:
- the attestation deadline falls inside the slot;
- the clock of the store shows the time of the event;
- the head of the store is a viable leaf;
- the view holds no other vote of the validator for the slot.

It takes three assumptions that can fail in reachable executions:
- the source of the vote is at least the epoch of the voting source of the head;
- each vote of the validator in its view is one that it signed;
- each source of those votes is at most the justified epoch of the store.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- A later vote is not slashable with an earlier one when its source passes the viable-leaf test.

That is, its source is at least an epoch that the test of a viable leaf allows.

The earlier source is at most the justified epoch `after`, and before its target unless zero. -/
theorem isSlashableAttestationData_eq_false_of_justified {old new : AttestationData}
    {after current voting : Epoch} (oldBelow : old.source.epoch ≤ after)
    -- The earlier source is before its target, or at the genesis epoch.
    (oldSettled : old.source.epoch.toNat + 1 ≤ old.target.epoch.toNat ∨ old.source.epoch.toNat = 0)
    (targets : old.target.epoch < new.target.epoch) (currentLe : new.target.epoch ≤ current)
    -- The epoch `voting` is the justified one, within two epochs of now, or `after` is genesis.
    (allowed : after = GENESIS_EPOCH ∨ voting = after ∨ current.toNat ≤ voting.toNat + 2)
    -- The later source is at least that epoch.
    (votingLe : voting ≤ new.source.epoch) :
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
    unfold lookaheadState at advanced
    split at advanced
    · exact (processSlots_invariant headHolds (mapError_ok_iff.mp advanced)).1
    · cases advanced
      exact headHolds
  obtain ⟨-, -, -, -, source, epoch⟩ := getAttestationData_eq_ok_iff.mp made
  have settled := UInt64.le_iff_toNat_le.mp holds.settled
  rw [getPreviousEpoch_toNat] at settled
  rw [source, epoch]
  omega

/-- **The honest vote of a store passes the slashable check of the honest signing rule.**

No vote of `v` in its view is slashable with the vote of the head of its store, in either order.

It takes four conditions that a caller meets:
- the attestation deadline falls inside the slot;
- the clock of the store shows the time of the event;
- the head of the store is a viable leaf;
- the view holds no other vote of the validator for the slot.

It takes three assumptions that can fail in reachable executions:
- the source of the vote is at least the epoch of the voting source of the head;
- each vote of the validator in its view is one that it signed;
- each source of those votes is at most the justified epoch of the store. -/
theorem Execution.notSlashable_of_viableHead {anchor : Store preset fork}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (sound : Invariant anchorState)
    -- Condition: the deadline falls inside the slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    (inSlot : due < config.SLOT_DURATION_MS)
    {v : ValidatorIndex} (honest : v ∈ J) {n : ℕ} {committeeIndex : CommitteeIndex}
    {data : AttestationData}
    -- The vote is for the slot of `v` in a committee, at its deadline, from the store's head.
    (assigned : assignment.committee v data.slot = some committeeIndex)
    (deadline : IsAttestationDeadline fork config genesisTimeMs data.slot (e.world n).time)
    (genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs)
    -- Condition: the clock of the store shows the time of the event.
    --
    -- Of being up to date, only the clock of the store is needed.
    (clock : ((e.world n).state v).timeMs.toNat = (e.world n).time)
    (honestData : HonestVoteData config checks ((e.world n).state v) data.slot committeeIndex
      data)
    -- Condition: the head of the store is a viable leaf.
    (viable : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isViableLeaf config head = .ok true)
    -- Assumption, can fail: the vote's source is at least the epoch of the head's voting source.
    --
    -- It can fail while an anchor after the genesis epoch is the head in a later epoch.
    (headSource : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ∃ source, ((e.world n).state v).getVotingSource config head.root = .ok source ∧
        source.epoch ≤ data.source.epoch)
    -- Assumption, can fail: each vote of `v` in its view is one that `v` signed by now.
    --
    -- It can fail since an attester slashing carries votes whose signatures no store checks.
    (own : ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = v → ∃ k ≤ n, MaySign config checks sources anchorState anchorBlock assignment
        genesisTimeMs v (e.world k).time ((e.world k).view v) ((e.world k).state v) y.2)
    -- Assumption, can fail: each vote of `v` in its view has a source at most the justified epoch.
    --
    -- It can fail when the advance of a head state justifies an epoch the store did not pull up.
    (sourceBound : ∀ m ∈ (e.world n).view v, ∀ y ∈ statements config checks anchorState
      anchorBlock m, y.1 = v →
      y.2.source.epoch ≤ ((e.world n).state v).justifiedCheckpoint.epoch)
    -- Condition: the view holds no other vote of `v` for the slot.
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
  have nowSlot := getCurrentSlot_of_attestationDeadline genesis clock deadline dueOk inSlot
  have oldSlot := getCurrentSlot_of_attestationDeadline oldGenesis oldUpToDate.1 oldDeadline
    dueOk inSlot
  obtain ⟨_, _, _, _, -, -, -, -, newMade⟩ := id honestData
  obtain ⟨_, _, _, _, -, -, -, -, oldMade⟩ := id oldData
  have oldSettled := HonestVoteData.source_settled (forwardAll k v honest) sound oldData
  -- The earlier slot is before the later one, and in an earlier epoch.
  have slotLe : y.2.slot ≤ data.slot := by
    have clockLe : ((e.world k).state v).timeMs ≤ ((e.world n).state v).timeMs :=
      UInt64.le_iff_toNat_le.mpr (by rw [oldUpToDate.1, clock]; exact e.monotone_time before)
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
  obtain ⟨newSource, newSourceOk, newEpoch⟩ := headSource head headOk
  have nowEpoch : ((e.world n).state v).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset data.slot) := by
    simp [Store.getCurrentStoreEpoch, nowSlot, bind, Except.bind, pure, Except.pure]
  have allowed := Store.isViableLeaf_justified (viable head headOk) newSourceOk nowEpoch
  exact isSlashableAttestationData_eq_false_of_justified (sourceBound m inView y signed own')
    oldSettled targets (UInt64.le_of_eq newTarget) allowed newEpoch

end Models.Network

end EthLib.Consensus
