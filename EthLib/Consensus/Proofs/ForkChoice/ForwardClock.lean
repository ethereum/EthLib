module

public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: stores whose clock never goes back

A tick that never sets the time back never lowers the current slot.

So a store built with such ticks keeps a defined current slot.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store after : Store preset fork}

/-- A tick to a time no earlier than that of the store does not lower its current slot. -/
theorem getCurrentSlot_le_of_onTick {timeMs : UInt64} {slot later : Slot}
    (forward : store.timeMs ≤ timeMs) (ticked : store.onTick config timeMs = .ok after)
    (current : store.getCurrentSlot config = .ok slot)
    (next : after.getCurrentSlot config = .ok later) : slot ≤ later := by
  rw [getCurrentSlot_onTick ticked] at next
  unfold Store.getCurrentSlot at current
  exact computeSlotAtTimeMs_mono forward (mapError_ok_iff.mp current) (mapError_ok_iff.mp next)

/-- A tick to a time no earlier than that of the store keeps the current slot defined.

It does not lower that slot. -/
theorem exists_getCurrentSlot_onTick_ge {timeMs : UInt64} {current : Slot}
    (forward : store.timeMs ≤ timeMs) (ticked : store.onTick config timeMs = .ok after)
    (slotOk : store.getCurrentSlot config = .ok current) :
    ∃ later, after.getCurrentSlot config = .ok later ∧ current ≤ later := by
  obtain ⟨tickSlot, _, tickOk, -⟩ := onTick_ok ticked
  refine ⟨tickSlot, ?_, ?_⟩
  · rw [getCurrentSlot_onTick ticked, tickOk]
  · exact getCurrentSlot_le_of_onTick forward ticked slotOk
      (by rw [getCurrentSlot_onTick ticked, tickOk])

/-- A forward store has a defined current slot when the slot duration is positive. -/
theorem ForwardReachable.exists_getCurrentSlot
    (forward : ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < config.SLOT_DURATION_MS) :
    ∃ current, store.getCurrentSlot config = .ok current := by
  induction forward with
  | anchor made =>
    exact ⟨_, getCurrentSlot_getForkchoiceStore positive made⟩
  | tick _ forward ticked holds =>
    obtain ⟨current, currentOk⟩ := holds
    obtain ⟨later, laterOk, -⟩ := exists_getCurrentSlot_onTick_ge forward ticked currentOk
    exact ⟨later, laterOk⟩
  | block _ step holds =>
    simpa only [(onBlock_sameClock step).getCurrentSlot] using holds
  | attestation _ step holds =>
    simpa only [(onAttestation_sameClock step).getCurrentSlot] using holds
  | attesterSlashing _ step holds =>
    simpa only [(onAttesterSlashing_sameClock step).getCurrentSlot] using holds
  | payloadAttestation _ step holds =>
    simpa only [(onPayloadAttestationMessage_sameClock step).getCurrentSlot] using holds
  | envelope _ step holds =>
    simpa only [(onExecutionPayloadEnvelope_sameClock step).getCurrentSlot] using holds

open Uint64 in
/-- The slot after one before a store's current slot exists, and starts by the store's clock.

The store must follow the model's time of genesis. -/
theorem nextSlotStart_le_clock {config : Config} {genesisTimeMs : UInt64}
    {store : Store preset fork}
    (genesisEq : store.genesisTimeMs = genesisTimeMs) {current slot : Slot}
    (currentOk : store.getCurrentSlot config = .ok current) (before : slot < current) :
    addChecked slot 1 = .ok (slot + 1) ∧ ∃ following,
      computeTimeAtSlotMs config genesisTimeMs (slot + 1) = .ok following ∧
      following.toNat ≤ store.timeMs.toNat := by
  have read := mapError_ok_iff.mp currentOk
  change computeSlotAtTimeMs config _ _ = .ok current at read
  rw [genesisEq] at read
  exact nextSlotStart_le_of_slotAtTime read before

end Store

end EthLib.Consensus
