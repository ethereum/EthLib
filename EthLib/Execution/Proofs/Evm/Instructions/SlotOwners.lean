module

public import EthLib.Execution.Proofs.Evm.Instructions.Static

import EthLib.Base.Proofs.MapM

/-!
# Proofs: SSTORE keeps the owners of slot charges in step with storage

In a frame transaction, a slot that was zero before the transaction and is not now owes a charge.

Its owner is the frame that paid that charge, and a refill of the slot goes back to that frame.

SSTORE keeps an owner recorded exactly for those slots.

So while the owners match storage, every refill that SSTORE makes has an owner.

Source: [EIP-8141][eip-8141], state-gas attribution and refills.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#state-gas-attribution-and-refills
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 bind_ok_iff mapError_ok_iff)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A slot has an owner exactly when its word was zero before the transaction and is not now.

SSTORE keeps this property, but not every step does.

A creation that reverts gives back the storage that it wiped.

Yet its address stays recorded as created, so the original words of its slots read as zero. -/
def FrameTxState.OwnersMatchStorage (frame : FrameTxState) (state : TransactionState) : Prop :=
  ∀ address key, (frame.owner? address key).isSome = true ↔
    state.getStorageOriginal address key = 0 ∧ state.getStorage address key ≠ 0

/-- After an owner is recorded for a slot, it owns that slot, and other slots keep their owners. -/
theorem FrameTxState.owner?_setOwner (st : FrameTxState) (address other : Address)
    (key otherKey : Bytes32) (index : Nat) :
    (st.setOwner address key index).owner? other otherKey =
      if other = address ∧ otherKey = key then some index else st.owner? other otherKey := by
  by_cases ha : other = address
  · subst other
    by_cases hk : otherKey = key
    · subst otherKey
      simp [FrameTxState.setOwner, FrameTxState.owner?, Std.ExtTreeMap.getD_eq_getD_getElem?]
    · simp [FrameTxState.setOwner, FrameTxState.owner?, Std.ExtTreeMap.getD_eq_getD_getElem?,
        Std.ExtTreeMap.getElem?_insert, hk, Ne.symm hk]
  · simp [FrameTxState.setOwner, FrameTxState.owner?, Std.ExtTreeMap.getD_eq_getD_getElem?,
      Std.ExtTreeMap.getElem?_insert, ha, Ne.symm ha]

/-- After the owner of a slot is erased, it has none, and other slots keep their owners. -/
theorem FrameTxState.owner?_eraseOwner (st : FrameTxState) (address other : Address)
    (key otherKey : Bytes32) :
    (st.eraseOwner address key).owner? other otherKey =
      if other = address ∧ otherKey = key then none else st.owner? other otherKey := by
  by_cases ha : other = address
  · subst other
    by_cases hk : otherKey = key
    · subst otherKey
      simp [FrameTxState.eraseOwner, FrameTxState.owner?, Std.ExtTreeMap.getD_eq_getD_getElem?]
    · simp [FrameTxState.eraseOwner, FrameTxState.owner?, Std.ExtTreeMap.getD_eq_getD_getElem?,
        Std.ExtTreeMap.getElem?_erase, hk, Ne.symm hk]
  · simp [FrameTxState.eraseOwner, FrameTxState.owner?, Std.ExtTreeMap.getD_eq_getD_getElem?,
      Std.ExtTreeMap.getElem?_insert, ha, Ne.symm ha]

private theorem owner?_refillSlotStateGas (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) (amount : Nat) {view : FrameView}
    (frame : evm.message.txEnv.frame = some view) (other : Address) (otherKey : Bytes32) :
    (refillSlotStateGas evm address key amount).substate.frame.owner? other otherKey =
      if amount = 0 then evm.substate.frame.owner? other otherKey
      else (evm.substate.frame.eraseOwner address key).owner? other otherKey := by
  simp only [refillSlotStateGas, frame, FrameTxState.refillSlot]
  split
  · rfl
  · cases evm.substate.frame.owner? address key <;> dsimp only <;> split <;> rfl

private theorem owner?_of_chargeSlotStateGas_eq_ok {evm after : Evm fork Meter}
    {address : Address} {key : Bytes32} {amount : Nat} {view : FrameView}
    (frame : evm.message.txEnv.frame = some view)
    (charged : chargeSlotStateGas evm address key amount = .ok after)
    (other : Address) (otherKey : Bytes32) :
    after.substate.frame.owner? other otherKey =
      if amount = 0 then evm.substate.frame.owner? other otherKey
      else (evm.substate.frame.setOwner address key view.index).owner? other otherKey := by
  obtain ⟨mid, charged, result⟩ := bind_ok_iff.mp charged
  have context := chargeStateGas_sameContext charged
  simp only [context.message, frame, context.substate] at result
  split at result
  · cases result
    rw [ite_eq_left ‹amount = 0›, context.substate]
  · cases result
    rw [ite_eq_right ‹amount ≠ 0›]

omit [GasMeter Meter] in
private theorem frame_accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    (accessStorageKey evm address key).2.substate.frame = evm.substate.frame := by
  unfold accessStorageKey
  split <;> rfl

private theorem isSome_sstoreOwner_iff (glamsterdam : .glamsterdam ≤ fork)
    (owner : Option Nat) (index : Nat) (original current new : U256)
    (before : owner.isSome = true ↔ original = 0 ∧ current ≠ 0) :
    (if sstoreStateGas fork original current new = 0 then
      if sstoreStateRefill fork original current new = 0 then owner else none
    else some index).isSome = true ↔ original = 0 ∧ new ≠ 0 := by
  have price : STORAGE_SET_STATE_GAS ≠ 0 := by decide
  by_cases ho : original = 0#256 <;> by_cases hc : current = 0#256 <;>
    by_cases hn : new = 0#256 <;>
    simp [sstoreStateGas_eq, sstoreStateRefill_eq, glamsterdam, price, ho, hc, hn, before]

/-- From Glamsterdam, in a frame transaction, SSTORE keeps the owners in step with storage.

That holds also when it halts and keeps its reads. -/
theorem FrameTxState.OwnersMatchStorage.of_sstoreStep (glamsterdam : .glamsterdam ≤ fork)
    {evm after : Evm fork Meter} {view : FrameView}
    (frame : evm.message.txEnv.frame = some view)
    (live : evm.substate.frame.OwnersMatchStorage evm.state)
    (step : sstoreStep evm = .ok after) :
    after.substate.frame.OwnersMatchStorage after.state := by
  unfold sstoreStep at step
  split at step
  · cases step
  obtain ⟨⟨word, _⟩, popKey, step⟩ := bind_ok_iff.mp step
  obtain ⟨⟨new, e2⟩, popNew, step⟩ := bind_ok_iff.mp step
  have popped := (popWord_sameContext popKey).trans (popWord_sameContext popNew)
  dsimp only at step
  split at step
  · cases step
  let address := e2.message.currentTarget
  let key := U256.toBeBytes word
  let access := accessStorageKey e2 address key
  let read := recordStorageRead access.2 address key
  let original := e2.state.getStorageOriginal address key
  let current := e2.state.getStorage address key
  let refill := refillSlotStateGas read address key (sstoreStateRefill fork original current new)
  have readContext : StaticStep evm read :=
    ((StaticStep.of_sameContext popped).trans (staticStep_accessStorageKey e2 address key)).trans
      (staticStep_recordStorageRead access.2 address key)
  have readOwners : read.substate.frame = evm.substate.frame :=
    (frame_accessStorageKey e2 address key).trans (congrArg Substate.frame popped.substate)
  rcases keepReads_eq_ok step with step | ⟨_, rfl⟩
  · obtain ⟨paid, paidGas, step⟩ := bind_ok_iff.mp step
    obtain ⟨charged, paidState, step⟩ := bind_ok_iff.mp step
    have refillContext : StaticStep read refill := staticStep_refillSlotStateGas _ _ _ _
    have payContext := (chargeGas_sameContext paidGas : SameContext refill paid)
    have chargeContext := staticStep_chargeSlotStateGas paidState
    have beforeWrite := ((readContext.trans refillContext).trans
      (StaticStep.of_sameContext payContext)).trans chargeContext
    have paidFrame : paid.message.txEnv.frame = some view := by
      rw [payContext.message, refillContext.message, readContext.message, frame]
    -- After the refill, the owners are those before it, less the slot when the refill is positive.
    have paidOwner (other : Address) (otherKey : Bytes32) :
        paid.substate.frame.owner? other otherKey =
          if sstoreStateRefill fork original current new = 0 then
            evm.substate.frame.owner? other otherKey
          else (evm.substate.frame.eraseOwner address key).owner? other otherKey := by
      rw [payContext.substate, owner?_refillSlotStateGas read address key _
        ((congrArg (fun message => message.txEnv.frame) readContext.message).trans frame),
        readOwners]
    split at step
    · cases step
    obtain ⟨written, writtenState, step⟩ := bind_ok_iff.mp step
    have write : charged.state.setStorage address key new = .ok written :=
      mapError_ok_iff.mp writtenState
    cases step
    intro other otherKey
    change (charged.substate.frame.owner? other otherKey).isSome = true ↔
      written.getStorageOriginal other otherKey = 0 ∧ written.getStorage other otherKey ≠ 0
    rw [TransactionState.getStorageOriginal_setStorage write,
      beforeWrite.tracker.getStorageOriginal]
    have chargedOwner := owner?_of_chargeSlotStateGas_eq_ok paidFrame paidState other otherKey
    by_cases same : other = address ∧ otherKey = key
    · rw [chargedOwner, FrameTxState.owner?_setOwner, paidOwner, FrameTxState.owner?_eraseOwner,
        ite_eq_left same, ite_eq_left same]
      obtain ⟨rfl, rfl⟩ := same
      rw [TransactionState.getStorage_setStorage_self write]
      simp only [original, current, popped.state]
      exact isSome_sstoreOwner_iff glamsterdam _ _ _ _ _ (live _ _)
    · rw [TransactionState.getStorage_setStorage_of_ne write
          (Classical.not_and_iff_not_or_not.mp same),
        beforeWrite.tracker.getStorage, chargedOwner, FrameTxState.owner?_setOwner, paidOwner,
        FrameTxState.owner?_eraseOwner]
      -- Every branch leaves the owner of this slot as it was.
      repeat' split
      all_goals first | exact live other otherKey | exact (same ‹_ ∧ _›).elim
  · intro address key
    change (read.substate.frame.owner? address key).isSome = true ↔
      read.state.getStorageOriginal address key = 0 ∧ read.state.getStorage address key ≠ 0
    rw [readOwners, readContext.tracker.getStorageOriginal, readContext.tracker.getStorage]
    exact live address key

/-- With the owners in step with storage, a slot that SSTORE refills has a recorded owner. -/
theorem FrameTxState.OwnersMatchStorage.isSome_owner?_of_sstoreStateRefill_ne_zero
    {state : TransactionState} {frame : FrameTxState} {address : Address} {key : Bytes32}
    {new : U256} (live : frame.OwnersMatchStorage state)
    (refill : sstoreStateRefill fork (state.getStorageOriginal address key)
      (state.getStorage address key) new ≠ 0) :
    (frame.owner? address key).isSome = true := by
  obtain ⟨_, original, current, _⟩ := sstoreStateRefill_ne_zero refill
  exact (live address key).mpr ⟨original, current⟩

end EthLib.Execution.Evm
