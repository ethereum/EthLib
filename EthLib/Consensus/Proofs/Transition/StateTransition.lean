module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.StateTransition

/-!
# Proofs: the beacon state transition

The caching of a slot keeps the slot.

Each slot step moves it on by exactly one.

A valid block ran on the state at its slot.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- Clearing the availability of the next payload changes only the availability bits.

Their bit at the slot after the state's slot, in the circular buffer, is then false. -/
theorem unsetNextPayloadAvailability_ok {gloas : .glamsterdam ≤ fork}
    (computed : unsetNextPayloadAvailability state gloas = .ok after) :
    ∃ (next : Slot) (bits : Vector Bool preset.SLOTS_PER_HISTORICAL_ROOT.toNat),
      next.toNat = state.slot.toNat + 1 ∧
      writeCircular (state.executionPayloadAvailability gloas).bits next false = .ok bits ∧
      after = { state with executionPayloadAvailability := fun _ => ⟨bits⟩ } := by
  simp only [unsetNextPayloadAvailability, bind_ok_iff, liftArith, mapError_ok_iff,
    addChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨next, ⟨_, sum⟩, bits, written, rfl⟩ := computed
  exact ⟨next, bits, by simpa using sum, written, rfl⟩

/-- The fields that the caching of a slot writes. -/
structure SlotWrites (preset : Preset) (fork : Base.Fork) where
  /-- The state roots. -/
  stateRoots : RootedVector Root preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  /-- The block roots. -/
  blockRoots : RootedVector Root preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  /-- The latest block header. -/
  latestBlockHeader : BeaconBlockHeader
  /-- From Gloas, the payload availability bits. -/
  executionPayloadAvailability : Since .glamsterdam fork (ExecutionPayloadAvailability preset)

/-- The state with the fields that the caching of a slot writes taken from the writes. -/
abbrev SlotWrites.apply (w : SlotWrites preset fork) (state : BeaconState preset fork) :
    BeaconState preset fork :=
  { state with
    stateRoots := w.stateRoots
    blockRoots := w.blockRoots
    latestBlockHeader := w.latestBlockHeader
    executionPayloadAvailability := w.executionPayloadAvailability }

/-- The availability step of a slot changes only the availability bits. -/
theorem processNextPayloadAvailability_ok
    (computed : processNextPayloadAvailability state = .ok after) :
    ∃ availability : Since .glamsterdam fork (ExecutionPayloadAvailability preset),
      after = { state with executionPayloadAvailability := availability } := by
  unfold processNextPayloadAvailability at computed
  split at computed
  · obtain ⟨_, _, _, _, rfl⟩ := unsetNextPayloadAvailability_ok (liftAccessor_ok.mp computed)
    exact ⟨_, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨_, rfl⟩

/-- The caching of a slot changes only the state and block roots, the header and the payload bits.

The result is the state with those fields replaced. -/
theorem processSlot_ok (computed : processSlot state = .ok after) :
    ∃ w : SlotWrites preset fork, after = w.apply state := by
  unfold processSlot at computed
  simp only [bind_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, computed⟩ := computed
  obtain ⟨availability, rfl⟩ := processNextPayloadAvailability_ok computed
  exact ⟨⟨_, _, _, availability⟩, rfl⟩

/-- The caching of a slot writes one block root, at the position of the slot.

That root is the root of the latest block header of the result. -/
theorem processSlot_blockRoots (computed : processSlot state = .ok after) :
    ∃ root, hashTreeRoot after.latestBlockHeader = .ok root ∧
      writeCircular state.blockRoots.elements state.slot root = .ok after.blockRoots.elements := by
  unfold processSlot at computed
  simp only [bind_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, root, hashed, _, written, computed⟩ := computed
  have elements := writeCircularRooted_elements state.blockRoots state.slot root
  rw [written] at elements
  obtain ⟨_, rfl⟩ := processNextPayloadAvailability_ok computed
  exact ⟨root, hashed, elements.symm⟩

/-- The caching of a slot keeps the slot. -/
theorem processSlot_slot (computed : processSlot state = .ok after) : after.slot = state.slot := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  rfl

/-- From Gloas, after the caching of a slot, the payload of the next slot is not available.

Its bit is the one at the next slot modulo the length of the circular buffer. -/
theorem processSlot_nextPayloadUnavailable (gloas : .glamsterdam ≤ fork)
    (computed : processSlot state = .ok after) :
    (after.executionPayloadAvailability gloas).bits[(state.slot.toNat + 1) %
      preset.SLOTS_PER_HISTORICAL_ROOT.toNat]? = some false := by
  unfold processSlot at computed
  simp only [bind_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, computed⟩ := computed
  unfold processNextPayloadAvailability at computed
  split at computed
  · obtain ⟨next, bits, sum, written, rfl⟩ :=
      unsetNextPayloadAvailability_ok (liftAccessor_ok.mp computed)
    simpa [UInt64.toNat_mod, sum] using getElem?_writeCircular written
  · contradiction

/-- The caching of a slot keeps the flags of both epochs. -/
theorem processSlot_participation (computed : processSlot state = .ok after) :
    after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact ⟨rfl, rfl⟩

/-- One slot step caches the roots of the slot, then runs the epoch step if that slot ends an epoch.

It then moves the slot on by one. -/
theorem advanceSlot_ok (computed : advanceSlot config checks state = .ok after) :
    ∃ next cached epoched, next.toNat = state.slot.toNat + 1 ∧ processSlot state = .ok cached ∧
      epochIfLast config checks next cached = .ok epoched ∧
      after = { epoched with slot := next } := by
  simp only [advanceSlot, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    addChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨next, ⟨_, sum⟩, cached, cachedOk, epoched, epochedOk, rfl⟩ := computed
  simp only [UInt64.toNat_one] at sum
  exact ⟨next, cached, epoched, sum, cachedOk, epochedOk, rfl⟩

/-- The epoch step of a slot runs the epoch transition when the next slot starts an epoch.

At any other slot it keeps the state. -/
theorem epochIfLast_cases {next : Slot}
    (computed : epochIfLast config checks next state = .ok after) :
    next % preset.SLOTS_PER_EPOCH = 0 ∧ processEpoch config checks state = .ok after ∨
      next % preset.SLOTS_PER_EPOCH ≠ 0 ∧ after = state := by
  unfold epochIfLast at computed
  split at computed
  · exact .inl ⟨‹_›, computed⟩
  · exact .inr ⟨‹_›, (Except.ok.inj computed).symm⟩

/-- When `next` is a multiple of `SLOTS_PER_EPOCH`, the epoch step is the epoch transition. -/
theorem epochIfLast_of_boundary {next : Slot} (boundary : next % preset.SLOTS_PER_EPOCH = 0) :
    epochIfLast config checks next state = processEpoch config checks state := by
  simp only [epochIfLast, boundary, ↓reduceIte]

/-- When `next` is not a multiple of `SLOTS_PER_EPOCH`, the epoch step keeps the state. -/
theorem epochIfLast_of_inside {next : Slot} (inside : next % preset.SLOTS_PER_EPOCH ≠ 0) :
    epochIfLast config checks next state = .ok state := by
  simp only [epochIfLast, inside, ↓reduceIte, pure, Except.pure]

/-- One slot step moves the slot on by exactly one. -/
theorem advanceSlot_slot (computed : advanceSlot config checks state = .ok after) :
    after.slot.toNat = state.slot.toNat + 1 := by
  obtain ⟨_, _, _, sum, -, -, rfl⟩ := advanceSlot_ok computed
  exact sum

/-- Some count of slot steps moves the slot on by exactly that count. -/
theorem advanceSlots_slot :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        after.slot.toNat = state.slot.toNat + count
  | 0, _, _, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    rw [computed]
    rfl
  | count + 1, _, _, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    rw [advanceSlots_slot count rest, advanceSlot_slot first]
    omega

/-- Advancing to a slot that is not after the slot of the state fails. -/
theorem processSlots_of_le {slot : Slot} (notAfter : slot ≤ state.slot) :
    processSlots config checks state slot = .error (.slotNotAfter slot state.slot) := by
  have : ¬state.slot < slot := UInt64.not_lt.mpr notAfter
  simp [processSlots, ensure, this, bind, Except.bind]

/-- Advancing to a slot succeeds only when the slot is after that of the state.

The state then ends exactly at that slot. -/
theorem processSlots_slot {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    state.slot < slot ∧ after.slot = slot := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, later, advanced⟩ := computed
  refine ⟨later, UInt64.toNat_inj.mp ?_⟩
  rw [advanceSlots_slot _ advanced]
  have := UInt64.lt_iff_toNat_lt.mp later
  omega

/-- A valid signed block ran on the state at its slot.

When the result is validated, the block carries its proposer's signature on that state.

Its state root is then the root of the state after it. -/
theorem applySignedBlock_ok {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    (validateResult = true → verifyBlockSignature config checks state signed = .ok true) ∧
      processBlock config checks engine state signed.message = .ok after ∧
      (validateResult = true → hashTreeRoot after = .ok signed.message.stateRoot) := by
  simp only [applySignedBlock, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, signatureOk, processed, blockOk, _, rootOk, rfl⟩ := computed
  refine ⟨fun validate => ?_, blockOk, fun validate => ?_⟩
  · simp only [checkBlockSignature, validate, ↓reduceIte, bind_ok_iff, ensure_ok_iff]
      at signatureOk
    obtain ⟨verified, verifiedOk, _, rfl, _⟩ := signatureOk
    exact verifiedOk
  · simp only [checkStateRoot, validate, ↓reduceIte, bind_ok_iff, ensure_ok_iff, liftSsz_ok]
      at rootOk
    obtain ⟨root, rootOk, same⟩ := rootOk
    rw [rootOk, same]

/-- A valid signed block ran on the state advanced to its slot.

When the result is validated, the block carries its proposer's signature on that state.

Its state root is then the root of the state after it. -/
theorem stateTransition_ok {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    ∃ advanced, processSlots config checks state signed.message.slot = .ok advanced ∧
      advanced.slot = signed.message.slot ∧
      (validateResult = true → verifyBlockSignature config checks advanced signed = .ok true) ∧
      processBlock config checks engine advanced signed.message = .ok after ∧
      (validateResult = true → hashTreeRoot after = .ok signed.message.stateRoot) := by
  simp only [stateTransition, bind_ok_iff] at computed
  obtain ⟨advanced, slotsOk, applied⟩ := computed
  exact ⟨advanced, slotsOk, (processSlots_slot slotsOk).2, applySignedBlock_ok applied⟩

end EthLib.Consensus
