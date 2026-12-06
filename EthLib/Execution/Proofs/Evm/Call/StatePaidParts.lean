module

public import EthLib.Execution.Evm.Machine.FrameGas
public import EthLib.Execution.Proofs.Evm.Call.Run
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Instructions.Return
public import EthLib.Execution.Proofs.Evm.Instructions.Storage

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

/-- A pop spends only execution gas. -/
theorem gasSpent_popWord {evm after : Evm fork FrameGasMeter} {x : U256}
    (h : popWord evm = .ok (x, after)) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact gasSpent_refl _

/-- A push spends only execution gas. -/
theorem gasSpent_pushWord {evm after : Evm fork FrameGasMeter} {x : U256}
    (h : pushWord evm x = .ok after) : GasSpent evm after := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact gasSpent_refl _

/-- A charge of execution gas lowers only the gas left of the meter. -/
theorem FrameGasMeter.charge_eq_ok {meter after : FrameGasMeter} {amount : Nat}
    (h : GasMeter.charge meter amount = .ok after) :
    amount ≤ meter.gasLeft ∧ after = { meter with gasLeft := meter.gasLeft - amount } := by
  simp only [GasMeter.charge] at h
  split at h
  · cases h
  · cases h
    exact ⟨by omega, rfl⟩

/-- A charge of execution gas spends only execution gas. -/
theorem gasSpent_chargeGas {evm after : Evm fork FrameGasMeter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : GasSpent evm after := by
  obtain ⟨gas, hgas, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨-, rfl⟩ := FrameGasMeter.charge_eq_ok hgas
  exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩

/-- A charge of a price and of the growth of memory spends only execution gas. -/
theorem gasSpent_chargeGasAndMemory {evm after : Evm fork FrameGasMeter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    GasSpent evm after := by
  obtain ⟨_, hc, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (gasSpent_chargeGas hc :)

/-- An access to an address spends nothing. -/
theorem gasSpent_accessAddress (evm : Evm fork FrameGasMeter) (address : Address) :
    GasSpent evm (accessAddress evm address).2 := by
  obtain ⟨_, h⟩ := accessAddress_snd evm address
  rw [h]
  exact gasSpent_refl _

/-- An access to a slot spends nothing. -/
theorem gasSpent_accessStorageKey (evm : Evm fork FrameGasMeter) (address : Address)
    (key : Bytes32) : GasSpent evm (accessStorageKey evm address key).2 := by
  obtain ⟨_, h⟩ := accessStorageKey_snd evm address key
  rw [h]
  exact gasSpent_refl _

/-- A record of the read of an account spends nothing. -/
theorem gasSpent_recordAccountRead (evm : Evm fork FrameGasMeter) (address : Address) :
    GasSpent evm (recordAccountRead evm address) :=
  gasSpent_refl _

/-- A record of the read of a slot spends nothing. -/
theorem gasSpent_recordStorageRead (evm : Evm fork FrameGasMeter) (address : Address)
    (key : Bytes32) : GasSpent evm (recordStorageRead evm address key) :=
  gasSpent_refl _

/-- The pops of the topics of a log spend nothing. -/
theorem gasSpent_popTopics {evm after : Evm fork FrameGasMeter} {n : Nat}
    {topics : List Bytes32} (h : popTopics evm n = .ok (topics, after)) :
    GasSpent evm after := by
  induction n generalizing evm topics with
  | zero =>
    cases h
    exact gasSpent_refl _
  | succ k ih =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (gasSpent_popWord h1).trans (ih h2)

/-! ## The instructions that read and write only the stack, and KECCAK256 -/

/-- An instruction with one operand spends only execution gas. -/
theorem gasSpent_unaryOp {cost : Nat} {f : U256 → U256}
    {evm after : Evm fork FrameGasMeter} (h : unaryOp cost f evm = .ok after) :
    GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3)) :)

/-- An instruction with two operands spends only execution gas. -/
theorem gasSpent_binaryOp {cost : Nat} {f : U256 → U256 → U256}
    {evm after : Evm fork FrameGasMeter} (h : binaryOp cost f evm = .ok after) :
    GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
    (GasSpent.trans (gasSpent_chargeGas h3) (gasSpent_pushWord h4))) :)

/-- An instruction with three operands spends only execution gas. -/
theorem gasSpent_ternaryOp {cost : Nat} {f : U256 → U256 → U256 → U256}
    {evm after : Evm fork FrameGasMeter} (h : ternaryOp cost f evm = .ok after) :
    GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
    (GasSpent.trans (gasSpent_popWord h3)
      (GasSpent.trans (gasSpent_chargeGas h4) (gasSpent_pushWord h5)))) :)

/-- POP spends only execution gas. -/
theorem gasSpent_popStep {evm after : Evm fork FrameGasMeter}
    (h : popStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (gasSpent_chargeGas h2) :)

/-- PUSHn spends only execution gas. -/
theorem gasSpent_pushN {n : Fin 33} {evm after : Evm fork FrameGasMeter}
    (h : pushN n evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_chargeGas h1) (gasSpent_pushWord h2) :)

/-- DUPn spends only execution gas. -/
theorem gasSpent_dupN {n : Fin 16} {evm after : Evm fork FrameGasMeter}
    (h : dupN n evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (GasSpent.trans (gasSpent_chargeGas h1) (gasSpent_pushWord h2) :)

/-- SWAPn spends only execution gas. -/
theorem gasSpent_swapN {n : Fin 16} {evm after : Evm fork FrameGasMeter}
    (h : swapN n evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
    · cases h
      exact (gasSpent_chargeGas h1 :)
  · cases h

/-- DUPN spends only execution gas. -/
theorem gasSpent_dupnStep {evm after : Evm fork FrameGasMeter}
    (h : dupnStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
    · obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (GasSpent.trans (gasSpent_chargeGas h1) (gasSpent_pushWord h2) :)
  · cases h

/-- SWAPN spends only execution gas. -/
theorem gasSpent_swapnStep {evm after : Evm fork FrameGasMeter}
    (h : swapnStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
      exact (gasSpent_chargeGas h1 :)
    · cases h
  · cases h

/-- EXCHANGE spends only execution gas. -/
theorem gasSpent_exchangeStep {evm after : Evm fork FrameGasMeter}
    (h : exchangeStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
      exact (gasSpent_chargeGas h1 :)
    · cases h
  · cases h

/-- EXP spends only execution gas. -/
theorem gasSpent_expStep {evm after : Evm fork FrameGasMeter}
    (h : expStep fork evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
    (GasSpent.trans (gasSpent_chargeGas h3) (gasSpent_pushWord h4))) :)

/-- KECCAK256 spends only execution gas. -/
theorem gasSpent_keccak256Step {evm after : Evm fork FrameGasMeter}
    (h : keccak256Step evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
    (GasSpent.trans (gasSpent_chargeGasAndMemory h3) (gasSpent_pushWord h4))) :)

/-- Each instruction of the stack alone, and KECCAK256, spends only execution gas. -/
theorem gasSpent_stackOnlyStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : stackOnlyStep fork op = some f) (h : f evm = .ok after) : GasSpent evm after := by
  cases op <;> simp only [stackOnlyStep, Option.some.injEq, reduceCtorEq] at hf <;>
    (try split at hf) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hf) <;>
    subst hf <;> first
    | exact gasSpent_binaryOp h
    | exact gasSpent_unaryOp h
    | exact gasSpent_ternaryOp h
    | exact gasSpent_expStep h
    | exact gasSpent_keccak256Step h
    | exact gasSpent_popStep h
    | exact gasSpent_pushN h
    | exact gasSpent_dupN h
    | exact gasSpent_swapN h
    | exact gasSpent_dupnStep h
    | exact gasSpent_swapnStep h
    | exact gasSpent_exchangeStep h

/-! ## The instructions that move or read the program counter, and STOP -/

/-- An instruction that reads the frame spends only execution gas. -/
theorem gasSpent_readFrame {cost : Nat} {value : Evm fork FrameGasMeter → U256}
    {evm after : Evm fork FrameGasMeter} (h : readFrame cost value evm = .ok after) :
    GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_chargeGas h1) (gasSpent_pushWord h2) :)

/-- An instruction that reads a number of the environment spends only execution gas. -/
theorem gasSpent_readNumber {cost : Nat} {value : Evm fork FrameGasMeter → Nat}
    {evm after : Evm fork FrameGasMeter} (h : readNumber cost value evm = .ok after) :
    GasSpent evm after := by
  unfold readNumber at h
  split at h
  · exact gasSpent_readFrame h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h

/-- JUMP spends only execution gas. -/
theorem gasSpent_jumpStep {evm after : Evm fork FrameGasMeter}
    (h : jumpStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  have paid := GasSpent.trans (gasSpent_popWord h1) (gasSpent_chargeGas h2)
  split at h
  · cases h
    exact paid
  · cases h

/-- JUMPI spends only execution gas. -/
theorem gasSpent_jumpiStep {evm after : Evm fork FrameGasMeter}
    (h : jumpiStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  have paid := GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_popWord h2) (gasSpent_chargeGas h3))
  split at h
  · cases h
    exact paid
  · split at h
    · cases h
      exact paid
    · cases h

/-- JUMPDEST spends only execution gas. -/
theorem gasSpent_jumpdestStep {evm after : Evm fork FrameGasMeter}
    (h : jumpdestStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (gasSpent_chargeGas h1 :)

/-- Each instruction of the program counter, and STOP, spends only execution gas. -/
theorem gasSpent_controlFlowStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : controlFlowStep op = some f) (h : f evm = .ok after) : GasSpent evm after := by
  cases op <;> simp only [controlFlowStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
  case stop =>
    cases h
    exact gasSpent_refl _
  all_goals first
    | exact gasSpent_readFrame h
    | exact gasSpent_jumpStep h
    | exact gasSpent_jumpiStep h
    | exact gasSpent_jumpdestStep h

/-! ## The instructions that move bytes to or from memory -/

/-- MLOAD spends only execution gas. -/
theorem gasSpent_mloadStep {evm after : Evm fork FrameGasMeter}
    (h : mloadStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_chargeGasAndMemory h2) (gasSpent_pushWord h3)) :)

/-- MSTORE spends only execution gas. -/
theorem gasSpent_mstoreStep {evm after : Evm fork FrameGasMeter}
    (h : mstoreStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_popWord h2) (gasSpent_chargeGasAndMemory h3)) :)

/-- MSTORE8 spends only execution gas. -/
theorem gasSpent_mstore8Step {evm after : Evm fork FrameGasMeter}
    (h : mstore8Step evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_popWord h2) (gasSpent_chargeGasAndMemory h3)) :)

/-- MCOPY spends only execution gas. -/
theorem gasSpent_mcopyStep {evm after : Evm fork FrameGasMeter}
    (h : mcopyStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
    (GasSpent.trans (gasSpent_popWord h3) (gasSpent_chargeGasAndMemory h4))) :)

/-- CALLDATALOAD spends only execution gas. -/
theorem gasSpent_calldataloadStep {evm after : Evm fork FrameGasMeter}
    (h : calldataloadStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3)) :)

/-- A copy to memory spends only execution gas. -/
theorem gasSpent_copyToMemory {base : Nat} {source : ByteArray}
    {evm after : Evm fork FrameGasMeter} (h : copyToMemory base source evm = .ok after) :
    GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
    (GasSpent.trans (gasSpent_popWord h3) (gasSpent_chargeGasAndMemory h4))) :)

/-- RETURNDATACOPY spends only execution gas. -/
theorem gasSpent_returndatacopyStep {evm after : Evm fork FrameGasMeter}
    (h : returndatacopyStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  have paid := GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_popWord h2)
      (GasSpent.trans (gasSpent_popWord h3) (gasSpent_chargeGas h4)))
  split at h
  · cases h
  · cases h
    exact paid

/-- Each instruction that moves bytes to or from memory spends only execution gas. -/
theorem gasSpent_memoryDataStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : memoryDataStep op = some f) (h : f evm = .ok after) : GasSpent evm after := by
  cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
  case mload => exact gasSpent_mloadStep h
  case mstore => exact gasSpent_mstoreStep h
  case mstore8 => exact gasSpent_mstore8Step h
  case mcopy => exact gasSpent_mcopyStep h
  case calldataload => exact gasSpent_calldataloadStep h
  case calldatacopy | codecopy => exact gasSpent_copyToMemory h
  case returndatacopy => exact gasSpent_returndatacopyStep h
  all_goals exact gasSpent_readFrame h

/-! ## RETURN and REVERT -/

/-- A halt with output spends only execution gas. -/
theorem gasSpent_haltWithOutput {evm after : Evm fork FrameGasMeter}
    (h : haltWithOutput evm = .ok after) : GasSpent evm after := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, rfl⟩ := haltWithOutput_eq_ok h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_popWord h2) (gasSpent_chargeGasAndMemory h3)) :)

/-- RETURN spends only execution gas.

REVERT stops its frame with its own error, after a step that spends only execution gas. -/
theorem gasSpent_returnOpStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter} (hf : returnOpStep fork op = some f)
    (h : f evm = .ok after) :
    GasSpent evm after ∨ ∃ mid, GasSpent evm mid ∧ mid.running = false ∧
      after = { mid with error := some .revert } := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hf
  · subst hf
    exact .inl (gasSpent_haltWithOutput h)
  · split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      obtain ⟨mid, h1, rfl⟩ := revertStep_eq_ok h
      -- REVERT stops the frame with the revert error.
      exact .inr ⟨mid, gasSpent_haltWithOutput h1, (haltWithOutput_stops h1).2, rfl⟩
    · cases hf

/-! ## The instructions that read the environment -/

/-- BLOCKHASH spends only execution gas. -/
theorem gasSpent_blockhashStep {evm after : Evm fork FrameGasMeter}
    (h : blockhashStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3)) :)

/-- BLOBHASH spends only execution gas. -/
theorem gasSpent_blobhashStep {hf : .dencun ≤ fork}
    {evm after : Evm fork FrameGasMeter} (h : blobhashStep hf evm = .ok after) :
    GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3)) :)

/-- Each instruction that reads the environment spends only execution gas. -/
theorem gasSpent_environmentStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : environmentStep fork op = some f) (h : f evm = .ok after) : GasSpent evm after := by
  cases op <;> simp only [environmentStep, Option.some.injEq, reduceCtorEq] at hf
  case blockhash =>
    subst hf
    exact gasSpent_blockhashStep h
  case blobhash =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact gasSpent_blobhashStep h
    · cases hf
  all_goals (repeat' split at hf) <;> (try simp only [Option.some.injEq] at hf) <;> (try subst hf)
  all_goals first
    | cases hf
    | exact gasSpent_readFrame h
    | exact gasSpent_readNumber h

/-! ## The instructions that read another account -/

/-- BALANCE spends only execution gas. -/
theorem gasSpent_balanceStep {evm after : Evm fork FrameGasMeter}
    (h : balanceStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_accessAddress _ _)
      (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3 :))) :)

/-- EXTCODESIZE spends only execution gas. -/
theorem gasSpent_extcodesizeStep {evm after : Evm fork FrameGasMeter}
    (h : extcodesizeStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_accessAddress _ _)
      (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3 :))) :)

/-- EXTCODECOPY spends only execution gas. -/
theorem gasSpent_extcodecopyStep {evm after : Evm fork FrameGasMeter}
    (h : extcodecopyStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨word, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
    (GasSpent.trans (gasSpent_popWord h3) (GasSpent.trans (gasSpent_popWord h4)
      (GasSpent.trans (gasSpent_accessAddress _ _) (gasSpent_chargeGasAndMemory h5))))) :)

/-- EXTCODEHASH spends only execution gas. -/
theorem gasSpent_extcodehashStep {evm after : Evm fork FrameGasMeter}
    (h : extcodehashStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_accessAddress _ _)
      (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3 :))) :)

/-- Each instruction that reads another account spends only execution gas. -/
theorem gasSpent_accountStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : accountStep fork op = some f) (h : f evm = .ok after) : GasSpent evm after := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hf
  case balance =>
    subst hf
    exact gasSpent_balanceStep h
  case extcodesize =>
    subst hf
    exact gasSpent_extcodesizeStep h
  case extcodecopy =>
    subst hf
    exact gasSpent_extcodecopyStep h
  case extcodehash =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact gasSpent_extcodehashStep h
    · cases hf
  case selfbalance =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact (gasSpent_readFrame h :)
    · cases hf

/-! ## The instructions that use storage -/

/-- SLOAD spends only execution gas. -/
theorem gasSpent_sloadStep {evm after : Evm fork FrameGasMeter}
    (h : sloadStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_accessStorageKey _ _ _)
      (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3 :))) :)

/-! ## The instructions of transient storage -/

/-- TLOAD spends only execution gas. -/
theorem gasSpent_tloadStep {evm after : Evm fork FrameGasMeter}
    (h : tloadStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (GasSpent.trans (gasSpent_popWord h1)
    (GasSpent.trans (gasSpent_chargeGas h2) (gasSpent_pushWord h3)) :)

/-- TSTORE spends only execution gas. -/
theorem gasSpent_tstoreStep {evm after : Evm fork FrameGasMeter}
    (h : tstoreStep evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact (GasSpent.trans (gasSpent_popWord h1)
      (GasSpent.trans (gasSpent_popWord h2) (gasSpent_chargeGas h3)) :)

/-- TLOAD and TSTORE spend only execution gas. -/
theorem gasSpent_transientStorageStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : transientStorageStep fork op = some f) (h : f evm = .ok after) :
    GasSpent evm after := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf
  case tload =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact gasSpent_tloadStep h
    · cases hf
  case tstore =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact gasSpent_tstoreStep h
    · cases hf

/-! ## The LOG instructions -/

/-- LOGn spends only execution gas. -/
theorem gasSpent_logStep {n : Nat} {evm after : Evm fork FrameGasMeter}
    (h : logStep n evm = .ok after) : GasSpent evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact (GasSpent.trans (gasSpent_popWord h1) (GasSpent.trans (gasSpent_popWord h2)
      (GasSpent.trans (gasSpent_popTopics h3) (gasSpent_chargeGasAndMemory h4))) :)

/-- Each LOG instruction spends only execution gas. -/
theorem gasSpent_logOpStep {op : Op}
    {f : Evm fork FrameGasMeter → Except EvmError (Evm fork FrameGasMeter)}
    {evm after : Evm fork FrameGasMeter}
    (hf : logOpStep op = some f) (h : f evm = .ok after) : GasSpent evm after := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
  case log =>
    subst hf
    exact gasSpent_logStep h

end EthLib.Execution.Evm
