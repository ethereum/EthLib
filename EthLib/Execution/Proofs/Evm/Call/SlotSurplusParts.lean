module

public import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
public import EthLib.Execution.Proofs.Evm.Call.SlotSurplus

/-!
# Proofs: the parts of an instruction keep the error and the surplus of a frame

A frame keeps the surplus of another when it keeps its error and its surplus does not drop.

A pop, a push, an access, a record of a read and a charge keep the surplus.

So does each instruction that reads and writes only the stack, and KECCAK256.

So does each instruction of the program counter, of memory and of the environment.

So do RETURN, the reads of another account, SLOAD, TLOAD, TSTORE and each LOG.

REVERT instead stops its frame with an error, so the frame fails.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)

variable {fork : Fork}

/-- The frame `b` keeps the error of the frame `a`, and a surplus at least that of `a`.

That relation is a preorder. -/
def SurplusKept (a b : Evm fork StateGasMeter) : Prop :=
  b.error = a.error ∧ slotSurplus a ≤ slotSurplus b

/-! ## The relation and the parts of an instruction -/

/-- Every frame keeps its own surplus. -/
theorem surplusKept_refl (evm : Evm fork StateGasMeter) : SurplusKept evm evm :=
  ⟨rfl, le_rfl⟩

/-- Two steps that each keep the surplus keep it together. -/
theorem SurplusKept.trans {a b c : Evm fork StateGasMeter} (hab : SurplusKept a b)
    (hbc : SurplusKept b c) : SurplusKept a c :=
  ⟨hbc.1.trans hab.1, hab.2.trans hbc.2⟩

/-- A charge of state gas keeps the surplus. -/
theorem surplusKept_chargeStateGas {evm after : Evm fork StateGasMeter} {amount : Nat}
    (h : chargeStateGas evm amount = .ok after) : SurplusKept evm after := by
  obtain ⟨gas, hgas, h⟩ := Base.bind_ok_iff.mp h
  cases h
  -- A charge of state gas raises the net state gas, and keeps the state.
  have hused := StateGasMeter.stateGasUsed_chargeState hgas
  refine ⟨rfl, ?_⟩
  simp only [slotSurplus, hused]
  omega

/-- A step that only adds reads and keeps the meter and the error keeps the surplus. -/
theorem surplusKept_of_staticStep {a b : Evm fork StateGasMeter} (h : StaticStep a b)
    (hgas : b.gas = a.gas) (herr : b.error = a.error) : SurplusKept a b := by
  refine ⟨herr, le_of_eq ?_⟩
  simp only [slotSurplus, hgas, h.message, nonceOrCodeFreshSlots_of_readsMore h.tracker,
    stuckFreshSlots_of_readsMore h.tracker]

/-- Each part of an instruction that charges only execution gas keeps the surplus. -/
theorem surplusKept_chargeRules : ChargeRules (fork := fork) SurplusKept where
  trans := SurplusKept.trans
  static h gas error _ := surplusKept_of_staticStep h gas error
  charge h := by
    -- A charge of execution gas keeps the net state gas and the state.
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp h
    exact ⟨rfl, le_rfl⟩
  chargeMemory h := by
    -- The charge of execution gas keeps the surplus, and the growth of memory leaves it alone.
    obtain ⟨_, hm, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hm
    exact ⟨rfl, le_rfl⟩
  tstore _ _ _ _ := ⟨rfl, le_rfl⟩
  vouch _ _ _ _ := ⟨rfl, le_rfl⟩
  log _ _ := ⟨rfl, le_rfl⟩

/-- A pop keeps the surplus. -/
theorem surplusKept_popWord {evm after : Evm fork StateGasMeter} {x : U256}
    (h : popWord evm = .ok (x, after)) : SurplusKept evm after :=
  surplusKept_chargeRules.popWord_keeps h

/-- A push keeps the surplus. -/
theorem surplusKept_pushWord {evm after : Evm fork StateGasMeter} {x : U256}
    (h : pushWord evm x = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.pushWord_keeps h

/-- A charge of execution gas keeps the surplus. -/
theorem surplusKept_chargeGas {evm after : Evm fork StateGasMeter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.chargeGas_keeps h

/-- A charge of a price and of the growth of memory keeps the surplus. -/
theorem surplusKept_chargeGasAndMemory {evm after : Evm fork StateGasMeter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    SurplusKept evm after :=
  surplusKept_chargeRules.chargeGasAndMemory_keeps h

/-- An access to an address keeps the surplus. -/
theorem surplusKept_accessAddress (evm : Evm fork StateGasMeter) (address : Address) :
    SurplusKept evm (accessAddress evm address).2 :=
  surplusKept_chargeRules.accessAddress_keeps evm address

/-- An access to a slot keeps the surplus. -/
theorem surplusKept_accessStorageKey (evm : Evm fork StateGasMeter) (address : Address)
    (key : Bytes32) : SurplusKept evm (accessStorageKey evm address key).2 :=
  surplusKept_chargeRules.accessStorageKey_keeps evm address key

/-- A record of the read of an account keeps the surplus. -/
theorem surplusKept_recordAccountRead (evm : Evm fork StateGasMeter) (address : Address) :
    SurplusKept evm (recordAccountRead evm address) :=
  surplusKept_chargeRules.recordAccountRead_keeps evm address

/-- A record of the read of a slot keeps the surplus. -/
theorem surplusKept_recordStorageRead (evm : Evm fork StateGasMeter) (address : Address)
    (key : Bytes32) : SurplusKept evm (recordStorageRead evm address key) :=
  surplusKept_chargeRules.recordStorageRead_keeps evm address key

/-! ## The instructions -/

/-- Each instruction that reads and writes only the stack, and KECCAK256, keeps the surplus. -/
theorem surplusKept_stackOnlyStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter}
    (hf : stackOnlyStep fork op = some f) (h : f evm = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.stackOnlyStep_keeps hf h

/-- Each instruction that moves or reads the program counter, and STOP, keeps the surplus. -/
theorem surplusKept_controlFlowStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter}
    (hf : controlFlowStep op = some f) (h : f evm = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.controlFlowStep_keeps hf h

/-- Each instruction that moves bytes to or from memory keeps the surplus. -/
theorem surplusKept_memoryDataStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter}
    (hf : memoryDataStep op = some f) (h : f evm = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.memoryDataStep_keeps hf h

/-- RETURN keeps the surplus, and REVERT stops its frame with its own error, so it fails. -/
theorem surplusKept_returnOpStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (hf : returnOpStep fork op = some f)
    (h : f evm = .ok after) : SurplusKept evm after ∨ FailedFrame after := by
  rcases surplusKept_chargeRules.returnOpStep_keeps hf h with r | ⟨mid, -, stops, rfl⟩
  · exact .inl r
  -- REVERT stops the frame with the revert error.
  · exact .inr ⟨stops, by simp, .inl rfl⟩

/-- Each instruction that reads the environment keeps the surplus. -/
theorem surplusKept_environmentStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter}
    (hf : environmentStep fork op = some f) (h : f evm = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.environmentStep_keeps hf h

/-- Each instruction that reads another account keeps the surplus. -/
theorem surplusKept_accountStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter}
    (hf : accountStep fork op = some f) (h : f evm = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.accountStep_keeps hf h

/-- SLOAD keeps the surplus. -/
theorem surplusKept_sloadStep {evm after : Evm fork StateGasMeter}
    (h : sloadStep evm = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.sloadStep_keeps h

/-- TLOAD, TSTORE and VOUCH keep the surplus. -/
theorem surplusKept_transientStorageStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter}
    (hf : transientStorageStep fork op = some f) (h : f evm = .ok after) :
    SurplusKept evm after :=
  surplusKept_chargeRules.transientStorageStep_keeps hf h

/-- Each LOG instruction keeps the surplus. -/
theorem surplusKept_logOpStep {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter}
    (hf : logOpStep op = some f) (h : f evm = .ok after) : SurplusKept evm after :=
  surplusKept_chargeRules.logOpStep_keeps hf h

end EthLib.Execution.Evm
