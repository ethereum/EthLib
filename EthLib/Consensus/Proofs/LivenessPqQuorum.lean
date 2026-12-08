module

public import EthLib.Consensus.Proofs.LivenessPq
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.SlotCommitteeStake
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: the committees of the last slots of an epoch, which its justification misses

From PQ the votes of the last `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots of an epoch never count.

The members of their committees are active in the epoch.

They are at most that many shares of the active validators over the slots, plus one each.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The members of the committees of the last slots -/

/-- The members of the committees of the last `delay` slots of the current epoch.

The set takes each active validator of the epoch that sits in such a committee. -/
noncomputable def lastSlotsMembers (config : Config) (delay : Nat) {fork : Fork}
    (state : BeaconState preset fork) : Finset ValidatorIndex := by
  classical
  exact (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset.filter fun i =>
    ∃ (slot : Slot) (position : CommitteeIndex) (committee : Array ValidatorIndex),
      computeEpochAtSlot preset slot = getCurrentEpoch state ∧
      preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat % preset.SLOTS_PER_EPOCH.toNat + delay ∧
      position < getCommitteeCountPerSlot config state (getCurrentEpoch state) ∧
      getBeaconCommittee config state slot position = .ok committee ∧ i ∈ committee

/-- The members of the committees of the last slots are active in the current epoch. -/
theorem lastSlotsMembers_subset {delay : Nat} {fork : Fork} (state : BeaconState preset fork) :
    lastSlotsMembers config delay state ⊆
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
  classical
  exact Finset.filter_subset _ _

/-- Each member of a committee of one of the last slots of the current epoch is in the set. -/
theorem mem_lastSlotsMembers {delay : Nat} {fork : Fork} {state : BeaconState preset fork}
    {slot : Slot} {position : CommitteeIndex} {committee : Array ValidatorIndex}
    (epoch : computeEpochAtSlot preset slot = getCurrentEpoch state)
    (lastSlot : preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat % preset.SLOTS_PER_EPOCH.toNat + delay)
    (below : position < getCommitteeCountPerSlot config state (getCurrentEpoch state))
    (computed : getBeaconCommittee config state slot position = .ok committee) :
    ∀ i ∈ committee, i ∈ lastSlotsMembers config delay state := by
  classical
  intro i member
  refine Finset.mem_filter.mpr ⟨?_, slot, position, committee, epoch, lastSlot, below, computed,
    member⟩
  rw [List.mem_toFinset, ← epoch]
  exact mem_getActiveValidatorIndices_of_getBeaconCommittee computed member

/-- The committees of the last slots hold at most that many shares of the active validators.

Each share is the active count over the slots of an epoch, plus one.

The state is at the last slot of its epoch.

The committees of each slot of the epoch have values.
-/
theorem card_lastSlotsMembers_le {delay : Nat} {fork : Fork} {state : BeaconState preset fork}
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (committees : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch state →
      ∃ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
        (fun position => getBeaconCommittee config state slot position.toUInt64) = .ok committees) :
    (lastSlotsMembers config delay state).card ≤
      delay * ((getActiveValidatorIndices state (getCurrentEpoch state)).length /
        preset.SLOTS_PER_EPOCH.toNat + 1) := by
  -- The slot `k` slots before that of the state.
  let slotOf : Nat → Slot := fun k => UInt64.ofNat (state.slot.toNat - k)
  -- The members of the committees of that slot, when it is in the current epoch.
  let membersOf : Nat → Finset ValidatorIndex := fun k =>
    if inEpoch : computeEpochAtSlot preset (slotOf k) = getCurrentEpoch state then
      ((Classical.choose (committees (slotOf k) inEpoch)).flatMap Array.toList).toFinset
    else ∅
  -- Each such set holds at most one share.
  have each : ∀ k ∈ Finset.range delay, (membersOf k).card ≤
      (getActiveValidatorIndices state (getCurrentEpoch state)).length /
        preset.SLOTS_PER_EPOCH.toNat + 1 := by
    intro k _
    simp only [membersOf]
    split
    · next inEpoch =>
      have read := Classical.choose_spec (committees (slotOf k) inEpoch)
      have bound := sum_size_le_of_mapM_getBeaconCommittee
        (committees := Classical.choose (committees (slotOf k) inEpoch))
        (by rw [inEpoch]; exact read)
      rw [inEpoch] at bound
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_flatMap]
      simpa using bound
    · simp
  -- Each member sits in a committee of one of the last slots.
  classical
  have inside : lastSlotsMembers config delay state ⊆ (Finset.range delay).biUnion membersOf := by
    intro i member
    obtain ⟨-, slot, position, committee, epoch, lastSlot, below, computed, listed⟩ :=
      Finset.mem_filter.mp member
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
      rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
      · rw [zero, Nat.mod_zero] at last
        omega
      · exact positive
    -- The slot and the state share their epoch, and the state is at its last slot.
    have epochNat : slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
        state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      have same := congrArg UInt64.toNat epoch
      rwa [getCurrentEpoch_toNat, computeEpochAtSlot, UInt64.toNat_div] at same
    have slotSplit := Nat.div_add_mod slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [epochNat] at slotSplit
    have stateSplit := Nat.div_add_mod (state.slot.toNat + 1) preset.SLOTS_PER_EPOCH.toNat
    rw [last, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero last), Nat.mul_succ] at stateSplit
    have remainder := Nat.mod_lt slot.toNat positive
    have stateLt := state.slot.toNat_lt
    -- The slot is `k` slots before that of the state, for `k` below the delay.
    have slotEq : slotOf (preset.SLOTS_PER_EPOCH.toNat - 1 -
        slot.toNat % preset.SLOTS_PER_EPOCH.toNat) = slot := by
      apply UInt64.toNat_inj.mp
      simp only [slotOf, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    refine Finset.mem_biUnion.mpr ⟨preset.SLOTS_PER_EPOCH.toNat - 1 -
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    have inEpoch : computeEpochAtSlot preset (slotOf (preset.SLOTS_PER_EPOCH.toNat - 1 -
        slot.toNat % preset.SLOTS_PER_EPOCH.toNat)) = getCurrentEpoch state := by
      rw [slotEq]
      exact epoch
    -- Any list of the committees of that slot holds the member.
    have holds : ∀ list : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
        (fun position => getBeaconCommittee config state (slotOf (preset.SLOTS_PER_EPOCH.toNat -
          1 - slot.toNat % preset.SLOTS_PER_EPOCH.toNat)) position.toUInt64) = .ok list →
        i ∈ (list.flatMap Array.toList).toFinset := by
      intro list read
      have belowNat := UInt64.lt_iff_toNat_lt.mp below
      have entry := mapM_ok_getElem read position.toNat (by simpa using belowNat)
      simp only [List.getElem_range, UInt64.ofNat_toNat, slotEq, computed] at entry
      have committeeEq := Except.ok.inj entry
      rw [List.mem_toFinset, List.mem_flatMap]
      refine ⟨_, List.getElem_mem (by rw [mapM_ok_length read]; simpa using belowNat), ?_⟩
      rw [← committeeEq]
      exact Array.mem_toList_iff.mpr listed
    simp only [membersOf, dite_eq_left_of_eq_true (eq_true inEpoch)]
    exact holds _ (Classical.choose_spec (committees _ (of_eq_true (eq_true inEpoch))))
  calc (lastSlotsMembers config delay state).card
      ≤ ((Finset.range delay).biUnion membersOf).card := Finset.card_le_card inside
    _ ≤ ∑ k ∈ Finset.range delay, (membersOf k).card := Finset.card_biUnion_le
    _ ≤ (Finset.range delay).card •
          ((getActiveValidatorIndices state (getCurrentEpoch state)).length /
            preset.SLOTS_PER_EPOCH.toNat + 1) := Finset.sum_le_card_nsmul _ _ _ each
    _ = _ := by rw [Finset.card_range, smul_eq_mul]

/-! ## Two thirds without the last slots -/

/-- Honest validators outside the committees of the last slots keep two thirds at a later state.

A run continues `x` to `w`, and does not cross into PQ unless `x` is already there.

The state `w` is at the last slot of its epoch, and that epoch's activity is fixed at `x`.

The committees of each slot of that epoch have values at `w`.

The quorum premise is the drift step.

Take a part of the honest set, whose stake at `x` covers twice the active stake and an extra term.

That is, three times its stake does.

Then at `w` three times its stake covers twice the active stake.

The margin asks that bound at `x`, without any set of active validators of the epoch.

The set may hold at most `delay` shares of their count over the slots, plus one each. -/
theorem quorum_without_lastSlots {x w : ForkedBeaconState preset}
    (tail : Run config checks x w) (within : PqUncrossed x.fork w.fork)
    (fixed : getCurrentEpoch w.state ≤ activityFixedEpoch x.state)
    (last : (w.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (committees : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch w.state →
      ∃ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat).mapM
        (fun position => getBeaconCommittee config w.state slot position.toUInt64) =
          .ok committees)
    {delay extra : Nat} {honest : Finset ValidatorIndex}
    (quorum : ∀ part ⊆ honest,
      2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset + extra ≤
        3 * stake (fun i => balanceAt x.state i.toNat) part →
      2 * stake (fun i => balanceAt w.state i.toNat)
          (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
        3 * stake (fun i => balanceAt w.state i.toNat) part)
    (margin : ∀ excluded ⊆ (getActiveValidatorIndices x.state (getCurrentEpoch w.state)).toFinset,
      excluded.card ≤ delay *
        ((getActiveValidatorIndices x.state (getCurrentEpoch w.state)).length /
          preset.SLOTS_PER_EPOCH.toNat + 1) →
      2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset + extra ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded)) :
    2 * stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      3 * stake (fun i => balanceAt w.state i.toNat)
        (honest \ lastSlotsMembers config delay w.state) := by
  -- The run keeps the active validators of the epoch of `w`, so they are those of `x`.
  have same := (activeKept_of_chainSteps tail.chainSteps within).getActiveValidatorIndices_eq fixed
  have inside := lastSlotsMembers_subset (config := config) (delay := delay) w.state
  have counted := card_lastSlotsMembers_le (config := config) (delay := delay) last committees
  rw [same] at inside counted
  exact quorum _ Finset.sdiff_subset (margin _ inside counted)

end EthLib.Consensus
