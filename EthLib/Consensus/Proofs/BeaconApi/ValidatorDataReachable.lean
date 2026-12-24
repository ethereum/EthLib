module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorData
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.ForwardClock
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: the attestation data answers on a reachable store

A store that the handlers build never answers the attestation data with code 500.

Nor does it answer the payload attestation data with code 500.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}

namespace Store

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- A store that the handlers build holds the state after its head block. -/
theorem ReachableAt.blockState_of_getHead
    (reachable : ReachableAt config anchorState anchorBlock store) {head : ForkChoiceNode}
    (found : store.getHead config fork = .ok head) :
    ∃ state, store.blockStates[head.root]? = some ⟨fork, state⟩ := by
  obtain ⟨block, held⟩ := getHead_known found
  obtain ⟨_, atFork⟩ := reachable.block_of_fork held
  obtain ⟨state, stateHeld, -⟩ := reachable.blockStatesFromParents (atFork ▸ held)
  exact ⟨state, stateHeld⟩

end Store

namespace BeaconApi

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- A forward store with a head never answers the attestation data with code 500. -/
theorem produceAttestationData_ne_internal_of_forwardReachable
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- A slot lasts a positive time.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- An epoch has a slot.
    (epochPositive : 0 < preset.SLOTS_PER_EPOCH)
    -- An epoch has at most as many slots as the recorded block roots.
    (covered : preset.SLOTS_PER_EPOCH ≤ preset.SLOTS_PER_HISTORICAL_ROOT)
    -- Every slot that a clock reaches, plus the number of recorded block roots, fits in 64 bits.
    (room : (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat +
      preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The optimistic store and the request are any.
    {optimistic : OptimisticStore preset fork} {slot : Slot} {committeeIndex : CommitteeIndex}
    -- The store has the head `head`.
    {head : ForkChoiceNode} (found : store.getHead config fork = .ok head)
    -- The one step assumed, not proved: the empty slots from the head state, if any, succeed.
    (advances : ∀ headState, store.blockStates[head.root]? = some ⟨fork, headState⟩ →
      headState.slot < slot → ∃ after, processSlots config .bls headState slot = .ok after) :
    -- The answer never refuses with code 500, the code of an internal error.
    ¬ ∃ error, produceAttestationData config store optimistic slot committeeIndex =
      .error error ∧ error.code = 500 := by
  intro refused
  -- The store holds the head block and its state, and has a current slot.
  obtain ⟨block, held⟩ := Store.getHead_known found
  obtain ⟨headState, stateHeld⟩ := forward.reachable.blockState_of_getHead found
  obtain ⟨current, currentOk⟩ := forward.exists_getCurrentSlot positive
  -- Each cause of code 500 contradicts one of these facts.
  rcases produceAttestationData_internal_iff.mp refused with
    ⟨fault, noHead⟩ | ⟨found', got, rest⟩
  · rw [found] at noHead
    cases noHead
  rw [found, Except.ok.injEq] at got
  subst got
  rcases rest with noBlock | noState | ⟨-, forked, -, held', -, rest⟩
  · simp [held] at noBlock
  · rw [stateHeld] at noState
    cases noState
  -- The store holds the head state at the given fork.
  rw [stateHeld, Option.some.injEq] at held'
  subst held'
  rcases rest with ⟨fault, noSlot⟩ | ⟨current', currentOk', early, ⟨headState', same, rest⟩ |
    ⟨otherFork, -⟩⟩
  · rw [currentOk] at noSlot
    cases noSlot
  swap
  · exact otherFork rfl
  simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at same
  subst same
  rcases rest with ⟨later, fault, stuck⟩ | ⟨state, atSlot, fault, noRoot⟩
  -- The empty slots succeed by hypothesis.
  · obtain ⟨after, advanced⟩ := advances headState stateHeld later
    rw [advanced] at stuck
    cases stuck
  -- The slot is at most the current slot, which the clock bounds, so it leaves room for the roots.
  · have fits := slot_add_window_lt_of_le_slotAtTime (mapError_ok_iff.mp currentOk')
      (UInt64.le_iff_toNat_le.mp early) room
    -- The state at the slot sits at the slot, so the root of its target has a value.
    obtain ⟨root, rooted⟩ := getEpochBoundaryBlockRoot_ok (state := state)
      (headRoot := head.root) epochPositive covered
      (by rw [stateAtSlot_slot atSlot]; exact fits)
    rw [rooted] at noRoot
    cases noRoot

/-- On mainnet, a forward store with a head never answers the attestation data with code 500. -/
theorem produceAttestationData_ne_internal_of_forwardReachable_mainnet
    {anchorState : BeaconState .mainnet fork} {anchorBlock : BeaconBlock .mainnet fork}
    {store : Store .mainnet}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable .mainnet anchorState anchorBlock store)
    -- The optimistic store and the request are any.
    {optimistic : OptimisticStore .mainnet fork} {slot : Slot} {committeeIndex : CommitteeIndex}
    -- The store has the head `head`.
    {head : ForkChoiceNode} (found : store.getHead .mainnet fork = .ok head)
    -- The one step assumed, not proved: the empty slots from the head state, if any, succeed.
    (advances : ∀ headState, store.blockStates[head.root]? = some ⟨fork, headState⟩ →
      headState.slot < slot → ∃ after, processSlots .mainnet .bls headState slot = .ok after) :
    -- The answer never refuses with code 500, the code of an internal error.
    ¬ ∃ error, produceAttestationData .mainnet store optimistic slot committeeIndex =
      .error error ∧ error.code = 500 :=
  -- Slots of 12000 ms, epochs of 32 slots within the 8192 roots, and 64-bit room for those roots.
  produceAttestationData_ne_internal_of_forwardReachable forward (by decide) (by decide)
    (by decide) latest_slot_add_roots_lt_mainnet found advances

/-- On minimal, a forward store with a head never answers the attestation data with code 500. -/
theorem produceAttestationData_ne_internal_of_forwardReachable_minimal
    {anchorState : BeaconState .minimal fork} {anchorBlock : BeaconBlock .minimal fork}
    {store : Store .minimal}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : Store.ForwardReachable .minimal anchorState anchorBlock store)
    -- The optimistic store and the request are any.
    {optimistic : OptimisticStore .minimal fork} {slot : Slot} {committeeIndex : CommitteeIndex}
    -- The store has the head `head`.
    {head : ForkChoiceNode} (found : store.getHead .minimal fork = .ok head)
    -- The one step assumed, not proved: the empty slots from the head state, if any, succeed.
    (advances : ∀ headState, store.blockStates[head.root]? = some ⟨fork, headState⟩ →
      headState.slot < slot → ∃ after, processSlots .minimal .bls headState slot = .ok after) :
    -- The answer never refuses with code 500, the code of an internal error.
    ¬ ∃ error, produceAttestationData .minimal store optimistic slot committeeIndex =
      .error error ∧ error.code = 500 :=
  -- Slots of 6000 ms, epochs of 8 slots within the 64 roots, and 64-bit room for those roots.
  produceAttestationData_ne_internal_of_forwardReachable forward (by decide) (by decide)
    (by decide) latest_slot_add_roots_lt_minimal found advances

/-- A store with a head never answers the payload attestation data with code 500. -/
theorem producePayloadAttestationData_ne_internal_of_getHead {slot : Slot}
    {payloadPresent blobDataAvailable : Bool} {head : ForkChoiceNode}
    (found : store.getHead config fork = .ok head) :
    ¬ ∃ error, producePayloadAttestationData config fork store slot payloadPresent
      blobDataAvailable = .error error ∧ error.code = 500 := by
  rw [producePayloadAttestationData_internal_iff, found]
  simp

end BeaconApi

end EthLib.Consensus
