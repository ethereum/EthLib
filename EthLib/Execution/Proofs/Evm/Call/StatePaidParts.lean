module

public import EthLib.Execution.Evm.Machine.FrameGas
public import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
public import EthLib.Execution.Proofs.Evm.Call.Run

/-!
# Proofs: most parts of an instruction spend only the execution gas of a frame transaction

Under the meter of a frame transaction, a frame spends only execution gas when it keeps its pool.

It also keeps its baseline, its error, its message and its payer, and holds no more gas.

A pop, a push, an access, a record of a read and a charge of execution gas spend only execution gas.

So does each instruction that reads and writes only the stack, and KECCAK256.

So does each instruction of the program counter, of memory and of the environment.

So do RETURN, the reads of another account, SLOAD, TLOAD, TSTORE and each LOG.

REVERT instead stops its frame with its own error.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)

variable {fork : Fork}

/-- The frame `b` spends only execution gas from the frame `a`.

It keeps the error, the message, the payer, the pool and the baseline, and holds no more gas.

That relation is a preorder. -/
def GasSpent (a b : Evm fork FrameGasMeter) : Prop :=
  b.error = a.error ∧ b.message = a.message ∧ b.substate.frame.payer = a.substate.frame.payer ∧
    b.gas.pool = a.gas.pool ∧ b.gas.baseline = a.gas.baseline ∧ b.gas.gasLeft ≤ a.gas.gasLeft

/-! ## The relation and the parts of an instruction -/

/-- Every frame spends only execution gas from itself. -/
theorem gasSpent_refl (evm : Evm fork FrameGasMeter) : GasSpent evm evm :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- Two steps that each spend only execution gas spend only execution gas together. -/
theorem GasSpent.trans {a b c : Evm fork FrameGasMeter} (hab : GasSpent a b)
    (hbc : GasSpent b c) : GasSpent a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.1.trans hab.2.2.1,
    hbc.2.2.2.1.trans hab.2.2.2.1, hbc.2.2.2.2.1.trans hab.2.2.2.2.1,
    Nat.le_trans hbc.2.2.2.2.2 hab.2.2.2.2.2⟩

/-- A frame with the meter, the error, the message and the payer of another spends nothing. -/
theorem GasSpent.of_eq {a b : Evm fork FrameGasMeter} (gas : b.gas = a.gas)
    (error : b.error = a.error) (message : b.message = a.message)
    (payer : b.substate.frame.payer = a.substate.frame.payer) : GasSpent a b := by
  refine ⟨error, message, payer, ?_, ?_, ?_⟩ <;> rw [gas]
  exact Nat.le_refl _

/-- A charge of execution gas lowers only the gas left of the meter. -/
theorem FrameGasMeter.charge_eq_ok {meter after : FrameGasMeter} {amount : Nat}
    (h : GasMeter.charge meter amount = .ok after) :
    amount ≤ meter.gasLeft ∧ after = { meter with gasLeft := meter.gasLeft - amount } := by
  simp only [GasMeter.charge] at h
  split at h
  · cases h
  · cases h
    exact ⟨by omega, rfl⟩

/-- Each part of an instruction that charges only execution gas spends only execution gas. -/
theorem gasSpent_chargeRules : ChargeRules (fork := fork) GasSpent where
  trans := GasSpent.trans
  static h gas error _ := .of_eq gas error h.message h.payer
  charge h := by
    obtain ⟨-, rfl⟩ := FrameGasMeter.charge_eq_ok h
    exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩
  chargeMemory h := by
    -- The charge of execution gas spends only execution gas, and the growth of memory nothing.
    obtain ⟨_, hm, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h
    obtain ⟨-, rfl⟩ := FrameGasMeter.charge_eq_ok hm
    exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩
  tstore _ _ _ _ := gasSpent_refl _
  vouch _ _ _ _ := gasSpent_refl _
  log _ _ := gasSpent_refl _

/-- A pop spends only execution gas. -/
theorem gasSpent_popWord {evm after : Evm fork FrameGasMeter} {x : U256}
    (h : popWord evm = .ok (x, after)) : GasSpent evm after :=
  gasSpent_chargeRules.popWord_keeps h

/-- A push spends only execution gas. -/
theorem gasSpent_pushWord {evm after : Evm fork FrameGasMeter} {x : U256}
    (h : pushWord evm x = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.pushWord_keeps h

/-- A charge of execution gas spends only execution gas. -/
theorem gasSpent_chargeGas {evm after : Evm fork FrameGasMeter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.chargeGas_keeps h

/-- A charge of a price and of the growth of memory spends only execution gas. -/
theorem gasSpent_chargeGasAndMemory {evm after : Evm fork FrameGasMeter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    GasSpent evm after :=
  gasSpent_chargeRules.chargeGasAndMemory_keeps h

/-- An access to an address spends nothing. -/
theorem gasSpent_accessAddress (evm : Evm fork FrameGasMeter) (address : Address) :
    GasSpent evm (accessAddress evm address).2 :=
  gasSpent_chargeRules.accessAddress_keeps evm address

/-- An access to a slot spends nothing. -/
theorem gasSpent_accessStorageKey (evm : Evm fork FrameGasMeter) (address : Address)
    (key : Bytes32) : GasSpent evm (accessStorageKey evm address key).2 :=
  gasSpent_chargeRules.accessStorageKey_keeps evm address key

/-- A record of the read of an account spends nothing. -/
theorem gasSpent_recordAccountRead (evm : Evm fork FrameGasMeter) (address : Address) :
    GasSpent evm (recordAccountRead evm address) :=
  gasSpent_chargeRules.recordAccountRead_keeps evm address

/-- A record of the read of a slot spends nothing. -/
theorem gasSpent_recordStorageRead (evm : Evm fork FrameGasMeter) (address : Address)
    (key : Bytes32) : GasSpent evm (recordStorageRead evm address key) :=
  gasSpent_chargeRules.recordStorageRead_keeps evm address key

/-! ## The instructions -/

/-- Each instruction of the stack alone, and KECCAK256, spends only execution gas. -/
theorem gasSpent_stackOnlyStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : stackOnlyStep fork op = some f) (h : f evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.stackOnlyStep_keeps hf h

/-- Each instruction of the program counter, and STOP, spends only execution gas. -/
theorem gasSpent_controlFlowStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : controlFlowStep op = some f) (h : f evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.controlFlowStep_keeps hf h

/-- Each instruction that moves bytes to or from memory spends only execution gas. -/
theorem gasSpent_memoryDataStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : memoryDataStep op = some f) (h : f evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.memoryDataStep_keeps hf h

/-- Each instruction that reads the environment spends only execution gas. -/
theorem gasSpent_environmentStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : environmentStep fork op = some f) (h : f evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.environmentStep_keeps hf h

/-- Each instruction that reads another account spends only execution gas. -/
theorem gasSpent_accountStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : accountStep fork op = some f) (h : f evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.accountStep_keeps hf h

/-- TLOAD, TSTORE and VOUCH spend only execution gas. -/
theorem gasSpent_transientStorageStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : transientStorageStep fork op = some f) (h : f evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.transientStorageStep_keeps hf h

/-- Each LOG instruction spends only execution gas. -/
theorem gasSpent_logOpStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : logOpStep op = some f) (h : f evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.logOpStep_keeps hf h

/-- RETURN spends only execution gas.

REVERT stops its frame with its own error, after a step that spends only execution gas. -/
theorem gasSpent_returnOpStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter} (hf : returnOpStep fork op = some f)
    (h : f evm = .ok after) :
    GasSpent evm after ∨ ∃ mid, GasSpent evm mid ∧ mid.running = false ∧
      after = { mid with error := some .revert } :=
  gasSpent_chargeRules.returnOpStep_keeps hf h

/-- SLOAD spends only execution gas. -/
theorem gasSpent_sloadStep {evm after : Evm fork FrameGasMeter}
    (h : sloadStep evm = .ok after) : GasSpent evm after :=
  gasSpent_chargeRules.sloadStep_keeps h

end EthLib.Execution.Evm
