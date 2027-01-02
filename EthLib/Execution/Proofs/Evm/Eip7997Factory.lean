module

public import EthLib.Execution.Proofs.Evm.Logic.Reach
import EthLib.Base.Proofs.Address
import EthLib.Base.Proofs.Except
public import EthLib.Execution.Evm.Machine.FrameGas
import EthLib.Execution.Proofs.Evm.Call.AccessesGrow
import EthLib.Execution.Proofs.Evm.Logic.Callee
import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
import EthLib.Execution.Proofs.Evm.Instructions.Return
import EthLib.Execution.Proofs.Evm.Logic.Copy
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame
public import EthLib.Execution.Proofs.Evm.Logic.Create
import EthLib.Execution.Proofs.Evm.Logic.Region
public import EthLib.Execution.Proofs.Evm.Logic.Rules
import EthLib.Execution.Proofs.Evm.Logic.Stack
import EthLib.Execution.Proofs.Evm.Padding.Basic

/-!
# Proofs: the deterministic CREATE2 factory of EIP-7997

On call data of at least 32 bytes, the factory creates with the first 32 bytes as salt.

Shorter call data is out of scope here.

The rest is the init code, and the run returns the new address, reverts with no data, or halts.

From Berlin, the success path also has its exact gas and the deposited code.

Before Glamsterdam one counter pays that gas; under the meter of EIP-8037 each meter is exact.

Sources: [EIP-7997, Specification][eip-7997], and [EIP-8037, Specification][eip-8037] for the meter.

[eip-7997]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7997.md#specification
[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm.DeterministicFactory

open EthLib.Base (Address Fork U256 toAddressMasked toAddressMasked_toU256)
open EthLib.Execution.State (MAX_NONCE TransactionState)
open EthLib.Execution.Evm.Logic
open GasCosts

/-- `FACTORY_ADDRESS` of [EIP-7997][eip-7997], `0x4e59…956c`, where the factory lives.

[eip-7997]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7997.md#specification -/
def FACTORY_ADDRESS : Address :=
  Address.ofNat 0x4e59b44847b379578588920cA78FbF26c0B4956C

/-- The runtime code of the factory, 69 bytes, as [EIP-7997][eip-7997] gives it.

The account of the factory in the state is out of scope here.

[eip-7997]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7997.md#specification -/
def runtimeCode : ByteArray := { data := #[0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0, 0x36, 0x01, 0x60, 0x00, 0x81, 0x60, 0x20, 0x82,
  0x37, 0x80, 0x35, 0x82, 0x82, 0x34, 0xf5, 0x80, 0x15, 0x15, 0x60, 0x39, 0x57, 0x81, 0x82, 0xfd,
  0x5b, 0x80, 0x82, 0x52, 0x50, 0x50, 0x50, 0x60, 0x14, 0x60, 0x0c, 0xf3] }

-- Each proof holds for every gas meter; the ones that run CREATE2 need Constantinople.
variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- For call data of at least 32 bytes, the size of the init code: the call data past the salt. -/
def initCodeSize (message : Message fork) : U256 :=
  BitVec.ofNat 256 (message.calldata.size - 32)

/-- The memory before CREATE2: the init code copied from the call data to offset 0. -/
def memoryBeforeCreate (message : Message fork) : ByteArray :=
  memoryWrite (memoryExtend .empty (extendMemory 0 [(0, initCodeSize message)]).expandBy) 0
    (bufferBytes message.calldata 32 (message.calldata.size - 32))

/-! ## The frames of a run -/

/-- The frame runs the factory at `pc`, for `message`, with `stack` and `memory`, and no error. -/
private structure Frame (message : Message fork) (pc : Nat) (stack : List U256)
    (memory : ByteArray) (evm : Evm fork Meter) : Prop where
  /-- The frame runs the code of the factory. -/
  code : evm.code = runtimeCode
  /-- It has the jump destinations of that code. -/
  jumps : evm.validJumpDestinations = validJumpDestinations runtimeCode
  /-- It runs `message`. -/
  message : evm.message = message
  /-- It is running. -/
  running : evm.running = true
  /-- It has no error. -/
  error : evm.error = none
  /-- Its program counter is `pc`. -/
  pc : evm.pc = pc
  /-- Its stack is `stack`. -/
  stack : evm.stack.val = stack
  /-- Its memory is `memory`. -/
  memory : evm.memory = memory

/-- The frame has halted exceptionally, or it meets `Q`. -/
private abbrev OrHalted (Q : Evm fork Meter → Prop) (evm : Evm fork Meter) : Prop :=
  (∃ before error, evm = exceptionalHalt before error) ∨ Q evm

omit [GasMeter Meter] in
/-- A frame that keeps the context of a frame of the run, at `pc` with `stack` and `memory`. -/
private theorem Frame.next {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {evm after : Evm fork Meter} (h : Frame message pc stack memory evm)
    {pc' : Nat} {stack' : List U256} {memory' : ByteArray}
    (code : after.code = evm.code) (valid : after.validJumpDestinations = evm.validJumpDestinations)
    (sent : after.message = evm.message) (running : after.running = evm.running)
    (error : after.error = evm.error) (hpc : after.pc = pc') (hstack : after.stack.val = stack')
    (hmemory : after.memory = memory') : Frame message pc' stack' memory' after :=
  ⟨code.trans h.code, valid.trans h.jumps, sent.trans h.message, running.trans h.running,
    error.trans h.error, hpc, hstack, hmemory⟩

/-- Two triples in turn, each of which may halt. -/
private theorem andThen {P Q R : Evm fork Meter → Prop}
    (first : Hoare fork P (OrHalted Q)) (second : Hoare fork Q (OrHalted R)) :
    Hoare fork P (OrHalted R) :=
  Triple.seq first (Triple.cases (Triple.of_imp fun _ h => .inl h) second)

variable [LawfulGasMeter Meter]

/-- One opcode at `pc` that pays a price, then gives a frame of `Q`, or halts out of gas. -/
private theorem pays {message : Message fork} {pc : Nat} {stack : List U256} {memory : ByteArray}
    {byte : UInt8} {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {Q : Evm fork Meter → Prop}
    -- The byte at `pc` is `byte`.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = byte)
    -- It is the opcode `op`, whose instruction is `run`.
    (decoded : Op.ofByte fork byte = some op) (hrun : instruction fork op = some run)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : op.pureAdmitted = true)
    -- From each frame at `pc`, the instruction pays a price, then gives a frame of `Q`.
    (paid : ∀ evm, Frame message pc stack memory evm → ∃ cost next,
      run evm = (GasMeter.charge evm.gas cost).map next ∧ ∀ gas, Q (next gas)) :
    -- Each frame at `pc` halts, or steps to a frame of `Q`.
    Hoare fork (Frame message pc stack memory) (OrHalted Q) := by
  refine Triple.of_step fun evm h => ?_
  obtain ⟨cost, next, hpaid, hq⟩ := paid evm h
  rcases Step.of_charge h.running h.code h.pc hlt hbyte decoded hrun (fun _ => admitted) hpaid with
    hs | ⟨gas, -, hs⟩
  · exact ⟨_, hs, .inl ⟨_, _, rfl⟩⟩
  · exact ⟨_, hs, .inr (hq gas)⟩

/-- PUSHn at `pc` pushes the word `word` of the code. -/
private theorem push {message : Message fork} {pc : Nat} {stack : List U256} {memory : ByteArray}
    {n : Fin 33} {byte : UInt8} {word : U256} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = byte) (decoded : Op.ofByte fork byte = some (.push n))
    (hword : pushData runtimeCode pc n = word) (room : stack.length < STACK_LIMIT) :
    Hoare fork (Frame (Meter := Meter) message pc stack memory)
      (OrHalted (Frame message (pc + (1 + n)) (word :: stack) memory)) :=
  pays hlt hbyte decoded (instruction_push n) rfl fun evm h =>
    ⟨_, _, pushN_of_length_lt (by rw [h.stack]; exact room), fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc])
        (by simp only [h.code, h.pc, h.stack, hword]) h.memory⟩

/-- An instruction that reads `word` from the frame at `pc` pushes it. -/
private theorem read {message : Message fork} {pc : Nat} {stack : List U256} {memory : ByteArray}
    {byte : UInt8} {op : Op} {cost : Nat} {value : Evm fork Meter → U256} {word : U256}
    -- The byte at `pc` is `byte`.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = byte)
    -- It is the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- Its instruction reads `value` of the frame and pushes it.
    (hrun : instruction fork op = some (readFrame cost value))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : op.pureAdmitted = true)
    -- That value is `word` in each frame of `message`.
    (hvalue : ∀ evm, evm.message = message → value evm = word)
    -- The stack has room for one more word.
    (room : stack.length < STACK_LIMIT) :
    -- The frame halts, or goes on with `word` pushed.
    Hoare fork (Frame (Meter := Meter) message pc stack memory)
      (OrHalted (Frame message (pc + 1) (word :: stack) memory)) :=
  pays hlt hbyte decoded hrun admitted fun evm h =>
    ⟨_, _, readFrame_of_length_lt (by rw [h.stack]; exact room), fun gas =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc])
        (by simp only [h.stack, hvalue { evm with gas } h.message]) h.memory⟩

/-- DUP(n + 1) at `pc` copies the word `x` at depth `n`. -/
private theorem dup {message : Message fork} {pc : Nat} {stack : List U256} {memory : ByteArray}
    {n : Fin 16} {byte : UInt8} {x : U256} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = byte) (decoded : Op.decode byte = some (.dup n))
    (hx : stack[n.val]? = some x) (room : stack.length < STACK_LIMIT) :
    Hoare fork (Frame (Meter := Meter) message pc stack memory)
      (OrHalted (Frame message (pc + 1) (x :: stack) memory)) :=
  pays hlt hbyte (ofByte_of_decode decoded (Nat.zero_le _)) (instruction_dup n) rfl fun evm h =>
    ⟨_, _, dupN_of_getElem? (by rw [h.stack]; exact hx)
      (by rw [h.stack]; exact room), fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc])
        (by simp only [h.stack]) h.memory⟩

/-- POP at `pc` drops the top word. -/
private theorem pop {message : Message fork} {pc : Nat} {x : U256} {stack : List U256}
    {memory : ByteArray} (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x50) :
    Hoare fork (Frame (Meter := Meter) message pc (x :: stack) memory)
      (OrHalted (Frame message (pc + 1) stack memory)) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) rfl rfl fun evm h =>
    ⟨_, _, popStep_cons h.stack, fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc]) rfl h.memory⟩

/-- ADD at `pc` adds the two top words. -/
private theorem addition {message : Message fork} {pc : Nat} {x y : U256} {stack : List U256}
    {memory : ByteArray} (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x01) :
    Hoare fork (Frame (Meter := Meter) message pc (x :: y :: stack) memory)
      (OrHalted (Frame message (pc + 1) (add x y :: stack) memory)) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_add rfl fun evm h =>
    ⟨_, _, binaryOp_cons h.stack, fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc]) rfl h.memory⟩

/-- ISZERO at `pc` tests the top word. -/
private theorem iszero {message : Message fork} {pc : Nat} {x : U256} {stack : List U256}
    {memory : ByteArray} (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x15) :
    Hoare fork (Frame (Meter := Meter) message pc (x :: stack) memory)
      (OrHalted (Frame message (pc + 1) (isZero x :: stack) memory)) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_iszero rfl fun evm h =>
    ⟨_, _, unaryOp_cons h.stack, fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc]) rfl h.memory⟩

/-- JUMPDEST at `pc` only pays. -/
private theorem jumpdest {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x5b) :
    Hoare fork (Frame (Meter := Meter) message pc stack memory)
      (OrHalted (Frame message (pc + 1) stack memory)) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_jumpdest rfl fun evm h =>
    ⟨_, _, jumpdestStep_eq evm, fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc]) h.stack
        h.memory⟩

/-- CALLDATALOAD at `pc` reads the word of the call data at the top offset. -/
private theorem calldataload {message : Message fork} {pc : Nat} {start : U256}
    {stack : List U256} {memory : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0x35) :
    Hoare fork (Frame (Meter := Meter) message pc (start :: stack) memory)
      (OrHalted (Frame message (pc + 1) (loadWord message.calldata start.toNat 32 :: stack)
        memory)) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_calldataload rfl fun evm h =>
    ⟨_, _, calldataloadStep_cons h.stack, fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc])
        (by simp only [h.message]) h.memory⟩

/-- CALLDATACOPY at `pc` copies `size` bytes of the call data from `offset` to `start`. -/
private theorem calldatacopy {message : Message fork} {pc : Nat} {start offset size : U256}
    {stack : List U256} {memory : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0x37) :
    Hoare fork (Frame (Meter := Meter) message pc (start :: offset :: size :: stack) memory)
      (OrHalted (Frame message (pc + 1) stack
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead message.calldata offset.toNat size.toNat).toArray⟩))) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_calldatacopy rfl fun evm h =>
    ⟨_, _, copyToMemory_cons h.stack, fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc]) rfl
        (by simp only [h.message, h.memory])⟩

/-- MSTORE at `pc` writes the word `value` at `start`. -/
private theorem mstore {message : Message fork} {pc : Nat} {start value : U256}
    {stack : List U256} {memory : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0x52) :
    Hoare fork (Frame (Meter := Meter) message pc (start :: value :: stack) memory)
      (OrHalted (Frame message (pc + 1) stack
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat (wordBytes value)))) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_mstore rfl fun evm h =>
    ⟨_, _, mstoreStep_cons h.stack, fun _ =>
      h.next rfl rfl rfl rfl rfl (by simp only [h.pc]) rfl
        (by simp only [h.memory])⟩

/-- The `size` bytes of memory from `start`, once memory grows to cover them. -/
private def returned (memory : ByteArray) (start size : U256) : ByteArray :=
  memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
    start.toNat size.toNat

/-- RETURN at `pc` stops with the bytes of memory that the two top words name. -/
private theorem «return» {message : Message fork} {pc : Nat} {start size : U256}
    {stack : List U256} {memory : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0xf3) :
    Hoare fork (Frame (Meter := Meter) message pc (start :: size :: stack) memory)
      (OrHalted fun evm => evm.running = false ∧ evm.error = none ∧
        evm.output = returned memory start size) :=
  pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_return rfl fun evm h =>
    ⟨_, _, returnStep_cons h.stack, fun _ =>
      ⟨rfl, h.error, by simp only [returned, h.memory]⟩⟩

/-- From Byzantium, REVERT at `pc` stops with those bytes and the revert error. -/
private theorem revert {message : Message fork} {pc : Nat} {start size : U256}
    {stack : List U256} {memory : ByteArray} (hfork : .byzantium ≤ fork)
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0xfd) :
    Hoare fork (Frame (Meter := Meter) message pc (start :: size :: stack) memory)
      (OrHalted fun evm => evm.running = false ∧ evm.error = some .revert ∧
        evm.output = returned memory start size) :=
  pays hlt hbyte (ofByte_of_decode rfl hfork) (instruction_revert hfork) rfl fun evm h =>
    ⟨_, _, by
      rw [revertStep_eq, returnStep_cons h.stack]
      exact (comp_map (f := Except EvmError) _ _ _).symm,
      fun _ => ⟨rfl, rfl, by
        show memoryReadBytes (memoryExtend evm.memory _) _ _ = _
        rw [h.memory]; rfl⟩⟩

/-- JUMPI at `pc` to the jump destination `target`: on 0 to the next opcode, else to `target`. -/
private theorem jumpi {message : Message fork} {pc : Nat} {target condition : U256}
    {stack : List U256} {memory : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0x57)
    (valid : isValidJumpDest (validJumpDestinations runtimeCode) target.toNat = true) :
    Hoare fork (Frame (Meter := Meter) message pc (target :: condition :: stack) memory)
      (OrHalted (Frame message (if condition = 0 then pc + 1 else target.toNat) stack
        memory)) := by
  by_cases zero : condition = 0
  · subst zero
    exact pays hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_jumpi rfl fun evm h =>
      ⟨_, _, jumpiStep_zero h.stack, fun _ =>
        h.next rfl rfl rfl rfl rfl (by simp only [h.pc, ite_true]) rfl
          h.memory⟩
  · rw [ite_eq_right zero]
    refine Triple.of_step fun evm h => ?_
    have hlt' : evm.pc < evm.code.size := by rw [h.code, h.pc]; exact hlt
    have decoded : Op.ofByte fork evm.code[evm.pc] = some .jumpi := by
      simp only [h.code, h.pc, hbyte]; exact ofByte_of_decode rfl (Nat.zero_le _)
    have hstep := step_of_instruction hlt' decoded instruction_jumpi (fun _ => rfl)
    cases hc : GasMeter.charge evm.gas OPCODE_JUMPI with
    | error e =>
      obtain rfl := LawfulGasMeter.charge_error hc
      refine ⟨_, Step.halt (e := .outOfGas) h.running ?_ rfl, .inl ⟨_, _, rfl⟩⟩
      have hs : evm.stack = ⟨target :: condition :: stack, h.stack ▸ evm.stack.property⟩ :=
        Subtype.ext h.stack
      rw [hstep]
      simp [jumpiStep, popWord, chargeGas, hs, Stack.pop, hc, bind, Except.bind, Functor.map,
        Except.map, pure, Except.pure]
    | ok gas =>
      have hjump := jumpiStep_of_isValidJumpDest h.stack zero hc
        (by rw [h.jumps]; exact valid)
      refine ⟨_, Step.of_instruction h.running hlt' decoded instruction_jumpi (fun _ => rfl) hjump,
        .inr ?_⟩
      exact h.next rfl rfl rfl rfl rfl rfl rfl h.memory

/-! ## CREATE2 under every gas meter -/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A push that succeeds puts the word on top of the stack. -/
private theorem pushWord_eq [GasMeter Meter] {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) :
    ∃ room, after = { evm with stack := ⟨x :: evm.stack.val, room⟩ } := by
  obtain ⟨stack, pushed, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨-, hv⟩ := Stack.push_eq_ok_iff.mp pushed
  obtain ⟨v, room⟩ := stack
  dsimp only at hv
  subst hv
  exact ⟨room, rfl⟩

omit [LawfulGasMeter Meter] in
/-- A charge of state gas that succeeds changes only the gas. -/
private theorem chargeStateGas_eq {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeStateGas evm amount = .ok after) : ∃ gas, after = { evm with gas } := by
  obtain ⟨gas, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ⟨gas, rfl⟩

omit [LawfulGasMeter Meter] in
/-- The creator resumes at the next opcode, with the new address or 0 on top of its stack. -/
private theorem resumeCreate_keeps {caller child after : Evm fork Meter} {newAccount : Nat}
    {address : Address} (h : resumeCreate fork caller newAccount address child = .ok after) :
    after.running = caller.running ∧ after.pc = caller.pc + 1 ∧ after.code = caller.code ∧
      after.message = caller.message ∧
      after.stack.val = (if child.error.isNone then address.toU256 else 0) :: caller.stack.val ∧
      after.memory = caller.memory ∧
      after.validJumpDestinations = caller.validJumpDestinations ∧ after.error = caller.error := by
  unfold resumeCreate at h
  rw [incorporateChild_eq] at h
  revert h
  generalize child.error.isNone = succeeded
  intro h
  cases succeeded <;>
  · obtain ⟨pushed, hp, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨room, rfl⟩ := pushWord_eq hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [LawfulGasMeter Meter] in
/-- The step of CREATE2 halts, pushes 0, or sends the message of the creation.

The message carries the value, and the init code that memory holds, at the CREATE2 address. -/
private theorem createStep_create2_cases {evm : Evm fork Meter} {value start size salt : U256}
    {rest : List U256} {result : StepResult fork Meter}
    -- The stack holds the four operands of CREATE2 on top of `rest`.
    (hs : evm.stack.val = value :: start :: size :: salt :: rest)
    -- The step of CREATE2 gives a result, not an error.
    (h : createStep .create2 evm = .ok result) :
    -- `memory` is memory grown to cover the init code, and `initCode` is that code.
    let memory := memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy
    let initCode := memoryReadBytes memory start.toNat size.toNat
    -- The step halts,
    (∃ before error, result = .next (exceptionalHalt before error)) ∨
    -- or it pushes 0 and moves on,
    (∃ after, result = .next after ∧ after.running = evm.running ∧ after.pc = evm.pc + 1 ∧
      after.code = evm.code ∧ after.message = evm.message ∧ after.stack.val = 0 :: rest ∧
      after.memory = memory ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
      after.error = evm.error) ∨
    -- or it sends the message of the creation.
    (∃ caller message resume, result = .child caller message resume ∧ message.value = value ∧
      message.code = initCode ∧
      message.currentTarget = create2Address evm.message.currentTarget salt initCode ∧
      -- It runs in the block and the transaction of the creator.
      message.blockEnv = evm.message.blockEnv ∧ message.txEnv = evm.message.txEnv ∧
      -- It moves its value, keeps the precompiles, and is no CALLCODE.
      message.shouldTransferValue = true ∧ message.disablePrecompiles = false ∧
      message.isCallCode = false ∧
      -- The child executes init code for the new account.
      message.creating = true ∧
      -- It takes the reservoir of the meter of the creator, which the creator gives up.
      (∃ meter : Meter, caller.gas = GasMeter.drain meter ∧
        message.reservoir = GasMeter.reservoir meter) ∧
      -- The creator then resumes with the new address, or 0, on top of `rest`.
      ∀ child after, resume child = .ok after → after.running = evm.running ∧
        after.pc = evm.pc + 1 ∧ after.code = evm.code ∧ after.message = evm.message ∧
        after.stack.val = (if child.error.isNone then
          (create2Address evm.message.currentTarget salt initCode).toU256 else 0) :: rest ∧
        after.memory = memory ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
        after.error = evm.error) := by
  intro memory initCode
  unfold createStep createStepUsing at h
  by_cases static : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · rw [ite_eq_left static] at h
    cases h
  rw [ite_eq_right static] at h
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  rw [popWord_of_cons hs] at h1; cases h1
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  rw [popWord_of_cons rfl] at h2; cases h2
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  rw [popWord_of_cons rfl] at h3; cases h3
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  simp only [CreateKind.popScheme, Base.bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h4
  obtain ⟨_, h4, rfl⟩ := h4
  rw [popWord_of_cons rfl] at h4; cases h4
  obtain ⟨paid, hpaid, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨charged, hc, hpaid⟩ := Base.bind_ok_iff.mp hpaid
  obtain ⟨gas, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
  cases hpaid
  obtain ⟨-, -, h⟩ := genericCreateUsing_eq_ok h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · -- The balance, the nonce or the depth stops the creation, and 0 is pushed.
    refine .inr (.inl ?_)
    generalize hskip : skipCall (fork := fork) (Meter := Meter) _ 0 0 = skipped at h
    cases skipped with
    | error _ => cases h
    | ok after =>
      cases h
      obtain ⟨pushed, hp, hskip⟩ := Base.bind_ok_iff.mp hskip
      cases hskip
      obtain ⟨room, rfl⟩ := pushWord_eq hp
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨address, hcreated, h⟩ := Base.bind_ok_iff.mp h
  simp only [CreateScheme.address, Except.ok.injEq] at hcreated
  subst hcreated
  rcases keepReads_eq_ok h with h | ⟨_, rfl⟩
  · obtain ⟨_, hc1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, rfl⟩ := chargeStateGas_eq hc1
    obtain ⟨_, hc2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc2
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · -- The message of the creation runs the init code at the new address.
      cases h
      refine .inr (.inr ⟨_, _, _, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩,
        fun child after resumed => ?_⟩)
      · simp [accessAddress_eq, recordAccountRead]
      · simp [accessAddress_eq, recordAccountRead]
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := resumeCreate_keeps resumed
      simp only [accessAddress_eq] at k1 k2 k3 k4 k5 k6 k7 k8
      exact ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    · -- A collision at the new address pushes 0.
      refine .inr (.inl ?_)
      obtain ⟨pushed, hp, h⟩ := Base.bind_ok_iff.mp h
      cases h
      obtain ⟨room, rfl⟩ := pushWord_eq hp
      refine ⟨_, rfl, ?_⟩
      simp only [accessAddress_eq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨_, _, rfl⟩

/-! ## From the start to CREATE2 -/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The sum of the size of the call data and `2^256 - 32` is the size of the init code. -/
private theorem add_eq_initCodeSize {message : Message fork}
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256) :
    add (BitVec.ofNat 256 message.calldata.size) (BitVec.ofNat 256 (2 ^ 256 - 32)) =
      initCodeSize message := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 256 message.calldata.size + BitVec.ofNat 256 (2 ^ 256 - 32)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, initCodeSize,
    BitVec.toNat_ofNat]
  omega

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The size of the init code as a number. -/
private theorem toNat_initCodeSize {message : Message fork}
    (hsize : message.calldata.size < 2 ^ 256) :
    (initCodeSize message).toNat = message.calldata.size - 32 := by
  rw [initCodeSize, BitVec.toNat_ofNat]
  omega

/-- From pc 0 to CREATE2 at pc 47: the operands of CREATE2 and the init code in memory. -/
private theorem toCreate2 {message : Message fork} (hlong : 32 ≤ message.calldata.size)
    (hsize : message.calldata.size < 2 ^ 256) :
    Hoare fork (Frame (Meter := Meter) message 0 [] .empty)
      (OrHalted (Frame message 47 [message.value, 0, initCodeSize message,
        loadWord message.calldata 0 32, 0, initCodeSize message]
        (memoryBeforeCreate message))) := by
  have decode := fun {byte : UInt8} {op : Op} (h : Op.decode byte = some op)
      (since : op.since = .frontier) =>
    ofByte_of_decode (fork := fork) h (since ▸ Nat.zero_le _)
  -- PUSH32 `2^256 - 32`, CALLDATASIZE and ADD leave the size of the init code.
  refine andThen (push (n := 32) (byte := 0x7f) (by decide) rfl (decode rfl rfl)
    (word := BitVec.ofNat 256 (2 ^ 256 - 32)) (by decide) (by decide)) ?_
  refine andThen (read (op := .calldatasize) (byte := 0x36) (by decide) rfl (decode rfl rfl) rfl rfl
    (word := BitVec.ofNat 256 message.calldata.size) (fun _ h => by rw [h])
    (by simp [STACK_LIMIT])) ?_
  refine andThen (addition (by decide) rfl) ?_
  rw [add_eq_initCodeSize hlong hsize]
  -- PUSH1 0, DUP2, PUSH1 32, DUP3 and CALLDATACOPY copy the init code to offset 0.
  refine andThen (push (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl) (word := 0)
    (by decide) (by simp [STACK_LIMIT])) ?_
  refine andThen (dup (n := 1) (byte := 0x81) (by decide) rfl rfl rfl (by simp [STACK_LIMIT])) ?_
  refine andThen (push (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl) (word := 32)
    (by decide) (by simp [STACK_LIMIT])) ?_
  refine andThen (dup (n := 2) (byte := 0x82) (by decide) rfl rfl rfl (by simp [STACK_LIMIT])) ?_
  refine andThen (calldatacopy (by decide) rfl) ?_
  have memory : memoryWrite (memoryExtend .empty
      (extendMemory ByteArray.empty.size [(0, initCodeSize message)]).expandBy) (0 : U256).toNat
      ⟨(bufferRead message.calldata (32 : U256).toNat (initCodeSize message).toNat).toArray⟩ =
      memoryBeforeCreate message := by
    rw [← bufferBytes_eq, toNat_initCodeSize hsize]
    rfl
  rw [memory]
  -- DUP1 and CALLDATALOAD read the salt, then DUP3, DUP3 and CALLVALUE end the operands.
  refine andThen (dup (n := 0) (byte := 0x80) (by decide) rfl rfl rfl (by simp [STACK_LIMIT])) ?_
  refine andThen (calldataload (by decide) rfl) ?_
  refine andThen (dup (n := 2) (byte := 0x82) (by decide) rfl rfl rfl (by simp [STACK_LIMIT])) ?_
  refine andThen (dup (n := 2) (byte := 0x82) (by decide) rfl rfl rfl (by simp [STACK_LIMIT])) ?_
  exact read (op := .callvalue) (byte := 0x34) (by decide) rfl (decode rfl rfl) rfl rfl
    (word := message.value) (fun _ h => by rw [h]) (by simp [STACK_LIMIT])

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The call data past its first 32 bytes, read with zeros past its end, is the call data's tail. -/
private theorem bufferBytes_tail (data : ByteArray) (hn : 32 ≤ data.size) :
    bufferBytes data 32 (data.size - 32) = data.extract 32 data.size := by
  unfold bufferBytes
  dsimp only
  by_cases h : 32 < data.size
  · rw [ite_eq_left h, show min (32 + (data.size - 32)) data.size = data.size by omega,
      ite_eq_left (by rw [ByteArray.size_extract]; omega)]
  · rw [ite_eq_right h, ite_eq_left (by show 0 = data.size - 32; omega)]
    exact (ByteArray.size_eq_zero_iff.mp (by rw [ByteArray.size_extract]; omega)).symm

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Memory that CREATE2 grows over the init code holds whole words, and the init code at 0. -/
private theorem grownMemory {message : Message fork}
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256) :
    -- Its size is a multiple of 32,
    (memoryExtend (memoryBeforeCreate message) (extendMemory (memoryBeforeCreate message).size
      [(0, initCodeSize message)]).expandBy).size % 32 = 0 ∧
    -- and the bytes of the init code from 0 are the call data past the salt.
    memoryReadBytes (memoryExtend (memoryBeforeCreate message)
      (extendMemory (memoryBeforeCreate message).size [(0, initCodeSize message)]).expandBy)
      (0 : U256).toNat (initCodeSize message).toNat =
        message.calldata.extract 32 message.calldata.size := by
  have hsizeWord := toNat_initCodeSize hsize
  have copied : (bufferBytes message.calldata 32 (message.calldata.size - 32)).size =
      (initCodeSize message).toNat := by
    rw [size_bufferBytes, hsizeWord]
  -- The grown memory covers the copy.
  have fit : 0 + (bufferBytes message.calldata 32 (message.calldata.size - 32)).size ≤
      ByteArray.empty.size + (extendMemory 0 [(0, initCodeSize message)]).expandBy := by
    rw [copied]
    by_cases zero : initCodeSize message = 0
    · rw [zero]; exact Nat.zero_le _
    · have := le_ceil32_add_expandBy 0 [(0, initCodeSize message)] (0, initCodeSize message)
        (List.mem_singleton_self _) zero
      rwa [ceil32_of_mod (by rfl)] at this
  have aligned : (memoryBeforeCreate message).size % 32 = 0 := by
    show (memoryWrite _ _ _).size % 32 = 0
    rw [size_memoryWrite_of_fit (fun _ => by rw [size_memoryExtend]; exact fit)]
    exact size_memoryExtend_mod (by rfl) _
  refine ⟨size_memoryExtend_mod aligned _, ?_⟩
  have held := ((holds_extend_write fit).memoryExtend
    (extendMemory (memoryBeforeCreate message).size [(0, initCodeSize message)]).expandBy).2
  rw [copied] at held
  rw [show (0 : U256).toNat = 0 from rfl]
  exact held.trans (bufferBytes_tail _ hlong)

/-! ## From CREATE2 to the end -/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The 20 low bytes of the word of an address are the address. -/
private theorem memoryReadBytes_wordBytes (address : Address) :
    memoryReadBytes (wordBytes address.toU256) 12 20 = { data := address.toArray } := by
  have h : toAddressMasked address.toU256 = address := toAddressMasked_toU256 address
  unfold toAddressMasked at h
  unfold memoryReadBytes wordBytes
  rw [ite_eq_right (by decide)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  rw [show address.toArray = (Vector.drop (U256.toBeBytes address.toU256) 12).toArray from
    congrArg Vector.toArray h.symm]
  generalize U256.toBeBytes address.toU256 = v
  simp

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The return of 20 bytes from 12 after the word of `address` is stored at 0 gives the address. -/
private theorem returned_address {memory : ByteArray} {address : Address}
    (aligned : memory.size % 32 = 0) :
    returned (memoryWrite (memoryExtend memory (extendMemory memory.size [(0, 32)]).expandBy)
      (0 : U256).toNat (wordBytes address.toU256)) 12 20 = { data := address.toArray } := by
  have word : (wordBytes address.toU256).size = 32 := Vector.size_toArray _
  have fit : (0 : U256).toNat + (wordBytes address.toU256).size ≤
      memory.size + (extendMemory memory.size [(0, 32)]).expandBy := by
    have := le_ceil32_add_expandBy memory.size [(0, 32)] (0, 32) (List.mem_singleton_self _)
      (by decide)
    rw [ceil32_of_mod aligned] at this
    rw [word]
    exact this
  have held := ((holds_extend_write fit).memoryExtend (extendMemory (memoryWrite (memoryExtend
    memory (extendMemory memory.size [(0, 32)]).expandBy) (0 : U256).toNat
    (wordBytes address.toU256)).size [(12, 20)]).expandBy).read (offset := 12) (length := 20)
    (by rw [word]; decide)
  rw [memoryReadBytes_wordBytes] at held
  have twenty : ({ data := address.toArray } : ByteArray).size = 20 := Vector.size_toArray _
  have read := held.2
  rw [twenty] at read
  exact read

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Two ISZERO give 0 exactly on 0. -/
private theorem isZero_isZero (word : U256) : isZero (isZero word) = 0 ↔ word = 0 := by
  unfold isZero
  split <;> simp_all

/-- The end of a run after CREATE2 left `result`: `address` if it is not 0, else a revert. -/
private def Ends (result : U256) (address : Address) (evm : Evm fork Meter) : Prop :=
  evm.running = false ∧
    ((result ≠ 0 ∧ evm.error = none ∧ evm.output = { data := address.toArray }) ∨
      (result = 0 ∧ evm.error = some .revert ∧ evm.output = .empty))

/-- From pc 48, with the result `result` of CREATE2 on top: return the address or revert. -/
private theorem fromCreate2 {message : Message fork} {result size : U256} {memory : ByteArray}
    {address : Address} (hfork : .byzantium ≤ fork)
    (hresult : result ≠ 0 → result = address.toU256) (aligned : memory.size % 32 = 0) :
    Hoare fork (Frame (Meter := Meter) message 48 [result, 0, size] memory)
      (OrHalted (Ends result address)) := by
  have decode := fun {byte : UInt8} {op : Op} (h : Op.decode byte = some op)
      (since : op.since = .frontier) =>
    ofByte_of_decode (fork := fork) h (since ▸ Nat.zero_le _)
  -- DUP1, ISZERO, ISZERO, PUSH1 57 and JUMPI jump to 57 on a nonzero result.
  refine andThen (dup (n := 0) (byte := 0x80) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT])) ?_
  refine andThen (iszero (by decide) rfl) ?_
  refine andThen (iszero (by decide) rfl) ?_
  refine andThen (push (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl) (word := 57)
    (by decide) (by simp [STACK_LIMIT])) ?_
  refine andThen (jumpi (by decide) rfl (by decide)) ?_
  by_cases zero : isZero (isZero result) = 0
  · -- On 0, DUP2, DUP3 and REVERT revert with no data.
    rw [ite_eq_left zero]
    refine andThen (dup (n := 1) (byte := 0x81) (by decide) rfl rfl rfl
      (by simp [STACK_LIMIT])) ?_
    refine andThen (dup (n := 2) (byte := 0x82) (by decide) rfl rfl rfl
      (by simp [STACK_LIMIT])) ?_
    refine Triple.consequence (revert hfork (by decide) rfl) (fun _ h => h) ?_
    rintro evm (halted | ⟨stopped, error, output⟩)
    · exact .inl halted
    · refine .inr ⟨stopped, .inr ⟨(isZero_isZero result).mp zero, error, ?_⟩⟩
      rw [output, returned]
      unfold memoryReadBytes
      exact ite_eq_left (by decide)
  · -- Otherwise the result is the address: JUMPDEST, then MSTORE stores it at 0.
    rw [ite_eq_right zero]
    have nonzero : result ≠ 0 := fun h => zero ((isZero_isZero result).mpr h)
    obtain rfl := hresult nonzero
    refine andThen (jumpdest (by decide) rfl) ?_
    refine andThen (dup (n := 0) (byte := 0x80) (by decide) rfl rfl rfl
      (by simp [STACK_LIMIT])) ?_
    refine andThen (dup (n := 2) (byte := 0x82) (by decide) rfl rfl rfl
      (by simp [STACK_LIMIT])) ?_
    refine andThen (mstore (by decide) rfl) ?_
    -- POP three times, PUSH1 20, PUSH1 12 and RETURN return the 20 bytes of the address.
    refine andThen (pop (by decide) rfl) ?_
    refine andThen (pop (by decide) rfl) ?_
    refine andThen (pop (by decide) rfl) ?_
    refine andThen (push (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl) (word := 20)
      (by decide) (by simp [STACK_LIMIT])) ?_
    refine andThen (push (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl) (word := 12)
      (by decide) (by simp [STACK_LIMIT])) ?_
    refine Triple.consequence («return» (by decide) rfl) (fun _ h => h) ?_
    rintro evm (halted | ⟨stopped, error, output⟩)
    · exact .inl halted
    · exact .inr ⟨stopped, .inl ⟨nonzero, error, output.trans (returned_address aligned)⟩⟩

/-- A run that stops, from a frame of a triple to the end, stops at the end. -/
private theorem runFrame_ends {P : Evm fork Meter → Prop} {result : U256} {address : Address}
    (h : Hoare fork P (OrHalted (Ends result address))) {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {evm stopped : Evm fork Meter} (hp : P evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped) :
    OrHalted (Ends result address) stopped := by
  obtain ⟨after, reach, ends⟩ := h evm hp
  have halted : after.running = false := by
    rcases ends with ⟨_, _, rfl⟩ | ⟨halted, -⟩
    · rfl
    · exact halted
  rw [runFrame_of_reaches reach halted within] at hs
  cases hs
  exact ends

/-- CREATE2 at pc 47, then the end: the run returns the new address, reverts or halts. -/
private theorem atCreate2 {message : Message fork} {salt size : U256} {memory : ByteArray}
    -- The fork has CREATE2.
    (hfork : .constantinople ≤ fork)
    -- Memory grown over the init code holds whole words.
    (aligned : (memoryExtend memory (extendMemory memory.size [(0, size)]).expandBy).size % 32 = 0)
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {evm stopped : Evm fork Meter}
    -- The frame is at CREATE2, with its operands on the stack.
    (h : Frame message 47 [message.value, 0, size, salt, 0, size] memory evm)
    -- Its gas is within the bound.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The run stops with `stopped`.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped) :
    -- It halts, or returns the address of the init code in grown memory, or reverts.
    OrHalted (fun stopped => ∃ result, Ends result (create2Address message.currentTarget salt
      (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(0, size)]).expandBy)
        (0 : U256).toNat size.toNat)) stopped) stopped := by
  have byzantium : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨hcode, hvalid, hmessage, hrunning, herror, hpc, hstack, hmemory⟩ := h
  have hlt : evm.pc < evm.code.size := by rw [hcode, hpc]; decide
  have decoded : Op.ofByte fork evm.code[evm.pc] = some .create2 := by
    simp only [hcode, hpc]
    exact ofByte_of_decode rfl hfork
  have hstep := step_of_messageInstruction hlt decoded instruction_create2
    (messageInstruction_create2 hfork) (fun _ => rfl)
  cases created : createStep .create2 evm with
  | error e =>
    rw [created] at hstep
    cases aborts : e.aborts
    · rw [runFrame_of_step_eq_error hrunning hstep aborts] at hs
      cases hs
      exact .inl ⟨_, _, rfl⟩
    · rw [runFrame_of_step_eq_abort hrunning hstep aborts] at hs
      cases hs
  | ok result =>
    rw [created] at hstep
    rcases createStep_create2_cases hstack created with ⟨_, _, rfl⟩ |
        ⟨after, rfl, ar, ap, ac, am, ast, amem, avj, aerr⟩ |
        ⟨caller, sent, resume, rfl, -, -, -, -, -, -, -, -, -, -, resumed⟩
    · -- The step halts.
      rw [runFrame_of_step_eq_next hrunning hstep, runFrame_of_running_eq_false rfl] at hs
      cases hs
      exact .inl ⟨_, _, rfl⟩
    · -- The step pushes 0.
      rw [runFrame_of_step_eq_next hrunning hstep] at hs
      rw [hmemory] at amem
      exact (runFrame_ends (fromCreate2 (result := 0) byzantium (fun h => absurd rfl h) aligned)
        ⟨ac.trans hcode, avj.trans hvalid, am.trans hmessage, ar.trans hrunning,
          aerr.trans herror, by rw [ap, hpc], ast, amem⟩ _ hs).imp_right fun h => ⟨_, h⟩
    · -- The step sends the message of the creation, which the runner runs.
      have lt : sent.gas < bound :=
        Nat.lt_of_lt_of_le (step_decreases fork hrunning hstep).1 within
      cases ran : runChild caller sent lt with
      | error e =>
        rw [runFrame_of_runChild_eq_error hrunning hstep lt ran] at hs
        cases hs
      | ok child =>
        cases back : resume child.1 with
        | error e =>
          cases aborts : e.aborts
          · rw [runFrame_of_step_eq_child_error hrunning hstep lt ran back aborts] at hs
            cases hs
            exact .inl ⟨_, _, rfl⟩
          · rw [runFrame_of_step_eq_child_abort hrunning hstep lt ran back aborts] at hs
            cases hs
        | ok after =>
          rw [runFrame_of_step_eq_child hrunning hstep lt ran back] at hs
          obtain ⟨ar, ap, ac, am, ast, amem, avj, aerr⟩ := resumed child.1 after back
          rw [hmessage, hmemory] at ast
          rw [hmemory] at amem
          refine (runFrame_ends (fromCreate2 byzantium ?_ aligned)
            ⟨ac.trans hcode, avj.trans hvalid, am.trans hmessage, ar.trans hrunning,
              aerr.trans herror, by rw [ap, hpc], ast, amem⟩ _ hs).imp_right fun h => ⟨_, h⟩
          intro nonzero
          by_cases succeeded : child.1.error.isNone = true
          · exact ite_eq_left succeeded
          · rw [ite_eq_right succeeded] at nonzero
            exact absurd rfl nonzero

/-! ## The factory -/

/-- From its start, the factory halts, or reaches CREATE2 with its operands and init code ready. -/
theorem reaches_create2 {evm : Evm fork Meter}
    -- The frame runs the factory code.
    (hcode : evm.code = runtimeCode)
    -- It has the jump destinations of that code.
    (hjumps : evm.validJumpDestinations = validJumpDestinations runtimeCode)
    -- It starts at pc 0 with an empty stack and memory.
    (hpc : evm.pc = 0) (hstack : evm.stack.val = []) (hmemory : evm.memory = .empty)
    -- It is running, with no error.
    (hrunning : evm.running = true) (herror : evm.error = none)
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ evm.message.calldata.size) (hsize : evm.message.calldata.size < 2 ^ 256) :
    -- The steps from the frame reach a frame `after`,
    ∃ after, Reaches (Step fork) evm after ∧
      -- which has halted,
      ((∃ before error, after = exceptionalHalt before error) ∨
        -- or runs the factory at CREATE2, for the same message, with no error,
        (after.code = runtimeCode ∧ after.message = evm.message ∧ after.running = true ∧
          after.error = none ∧ after.pc = 47 ∧
          -- with the jump destinations of the factory code,
          after.validJumpDestinations = validJumpDestinations runtimeCode ∧
          -- with the operands of CREATE2 on its stack, over 0, the offset of the end, and the size,
          after.stack.val = [evm.message.value, 0, initCodeSize evm.message,
            loadWord evm.message.calldata 0 32, 0, initCodeSize evm.message] ∧
          -- and the init code in memory.
          after.memory = memoryBeforeCreate evm.message)) := by
  obtain ⟨after, reach, ends⟩ := toCreate2 hlong hsize evm
    ⟨hcode, hjumps, rfl, hrunning, herror, hpc, hstack, hmemory⟩
  refine ⟨after, reach, ends.imp_right fun h => ?_⟩
  obtain ⟨hcode, hjumps, hmessage, hrunning, herror, hpc, hstack, hmemory⟩ := h
  exact ⟨hcode, hmessage, hrunning, herror, hpc, hjumps, hstack, hmemory⟩

omit [LawfulGasMeter Meter] in
/-- The step of CREATE2 fails, halts, pushes 0, or sends the creation, then pushes its result. -/
theorem create2_step (hfork : .constantinople ≤ fork) {evm : Evm fork Meter}
    -- The frame runs the factory code at CREATE2.
    (hcode : evm.code = runtimeCode) (hpc : evm.pc = 47)
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ evm.message.calldata.size) (hsize : evm.message.calldata.size < 2 ^ 256)
    -- The stack is the one that the factory reaches at CREATE2.
    (hstack : evm.stack.val = [evm.message.value, 0, initCodeSize evm.message,
      loadWord evm.message.calldata 0 32, 0, initCodeSize evm.message])
    -- So is memory.
    (hmemory : evm.memory = memoryBeforeCreate evm.message) :
    -- `address` is the CREATE2 address of the current account, the salt and the init code.
    let address := create2Address evm.message.currentTarget (loadWord evm.message.calldata 0 32)
      (evm.message.calldata.extract 32 evm.message.calldata.size)
    -- `Resumed result after`: `after` runs on past CREATE2 with `result` over 0 and the size.
    let Resumed (result : U256) (after : Evm fork Meter) : Prop :=
      after.running = evm.running ∧ after.pc = 48 ∧ after.code = runtimeCode ∧
        after.message = evm.message ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
        after.error = evm.error ∧ after.stack.val = [result, 0, initCodeSize evm.message] ∧
        -- Its memory holds whole words.
        after.memory.size % 32 = 0
    -- The step fails,
    (∃ error, step fork evm = .error error) ∨
    -- or halts the frame,
    (∃ before error, step fork evm = .ok (.next (exceptionalHalt before error))) ∨
    -- or, as the balance, the nonce, the depth or a collision stops the creation, pushes 0,
    (∃ after, step fork evm = .ok (.next after) ∧ Resumed 0 after) ∨
    -- or sends a message,
    (∃ caller message resume, step fork evm = .ok (.child caller message resume) ∧
      -- with the value of the call,
      message.value = evm.message.value ∧
      -- the call data past the salt as init code,
      message.code = evm.message.calldata.extract 32 evm.message.calldata.size ∧
      -- and `address` as target,
      message.currentTarget = address ∧
      -- then resumes with `address` if the creation succeeded, else 0.
      ∀ child after, resume child = .ok after →
        Resumed (if child.error.isNone then address.toU256 else 0) after) := by
  intro address Resumed
  have hlt : evm.pc < evm.code.size := by rw [hcode, hpc]; decide
  have decoded : Op.ofByte fork evm.code[evm.pc] = some .create2 := by
    simp only [hcode, hpc]
    exact ofByte_of_decode rfl hfork
  rw [step_of_messageInstruction hlt decoded instruction_create2
    (messageInstruction_create2 hfork) (fun _ => rfl)]
  obtain ⟨aligned, initCode⟩ := grownMemory hlong hsize
  cases created : createStep .create2 evm with
  | error e => exact .inl ⟨e, rfl⟩
  | ok result =>
    rcases createStep_create2_cases hstack created with ⟨before, error, rfl⟩ |
        ⟨after, rfl, ar, ap, ac, am, ast, amem, avj, aerr⟩ |
        ⟨caller, message, resume, rfl, hvalue, hinit, htarget, -, -, -, -, -, -, -, resumed⟩
    · exact .inr (.inl ⟨before, error, rfl⟩)
    · rw [hmemory] at amem
      rw [hpc] at ap
      rw [hcode] at ac
      exact .inr (.inr (.inl ⟨after, rfl, ar, ap, ac, am, avj, aerr, ast, amem ▸ aligned⟩))
    · rw [hmemory, initCode] at hinit htarget
      refine .inr (.inr (.inr ⟨caller, message, resume, rfl, hvalue, hinit, htarget,
        fun child after back => ?_⟩))
      obtain ⟨ar, ap, ac, am, ast, amem, avj, aerr⟩ := resumed child after back
      rw [hmemory, initCode] at ast
      rw [hmemory] at amem
      rw [hpc] at ap
      rw [hcode] at ac
      exact ⟨ar, ap, ac, am, avj, aerr, ast, amem ▸ aligned⟩

/-- After CREATE2, the factory returns the address that CREATE2 left, or reverts if it left 0. -/
theorem runFrame_from_create2 (hfork : .byzantium ≤ fork) {bound : Nat}
    -- The runner of messages, and the frame.
    (runChild : MessageRunner fork Meter bound) (evm : Evm fork Meter)
    -- The gas of the frame is within the bound.
    (within : GasMeter.gasHeld evm.gas ≤ bound) {stopped : Evm fork Meter}
    {result size : U256} {address : Address}
    -- The frame runs the factory code,
    (hcode : evm.code = runtimeCode)
    -- with the jump destinations of that code.
    (hjumps : evm.validJumpDestinations = validJumpDestinations runtimeCode)
    -- It is running with no error, just past CREATE2.
    (hrunning : evm.running = true) (herror : evm.error = none) (hpc : evm.pc = 48)
    -- CREATE2 left `result` over 0 and `size`.
    (hstack : evm.stack.val = [result, 0, size])
    -- A result other than 0 is the address `address`; an address whose word is 0 is out of scope.
    (hresult : result ≠ 0 → result = address.toU256)
    -- Memory holds whole words.
    (aligned : evm.memory.size % 32 = 0)
    -- The run stops with the frame `stopped`.
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped) :
    -- The frame stops,
    stopped.running = false ∧
      -- with the 20 bytes of `address` if the result is not 0,
      ((result ≠ 0 ∧ stopped.error = none ∧ stopped.output = { data := address.toArray }) ∨
        -- or with a revert and no data if it is 0,
        (result = 0 ∧ stopped.error = some .revert ∧ stopped.output = .empty) ∨
        -- or with an exceptional halt, which consumes all its gas.
        ∃ before error, stopped = exceptionalHalt before error) := by
  have ends := runFrame_ends (fromCreate2 hfork hresult aligned)
    ⟨hcode, hjumps, rfl, hrunning, herror, hpc, hstack, rfl⟩ within hrun
  rcases ends with ⟨_, _, rfl⟩ | ⟨halted, returned | reverted⟩
  · exact ⟨rfl, .inr (.inr ⟨_, _, rfl⟩)⟩
  · exact ⟨halted, .inl returned⟩
  · exact ⟨halted, .inr (.inl reverted)⟩

/-- A run of the factory returns its CREATE2 address, reverts with no data, or halts. -/
theorem runFrame_outcome (hfork : .constantinople ≤ fork) {bound : Nat}
    -- The runner of messages, any, so the creation may succeed or fail, and the frame.
    (runChild : MessageRunner fork Meter bound) (evm : Evm fork Meter)
    -- The gas of the frame is within the bound.
    (within : GasMeter.gasHeld evm.gas ≤ bound) {stopped : Evm fork Meter}
    -- The frame runs the factory code.
    (hcode : evm.code = runtimeCode)
    -- It has the jump destinations of that code.
    (hjumps : evm.validJumpDestinations = validJumpDestinations runtimeCode)
    -- It starts at pc 0 with an empty stack and memory.
    (hpc : evm.pc = 0) (hstack : evm.stack.val = []) (hmemory : evm.memory = .empty)
    -- It is running, with no error.
    (hrunning : evm.running = true) (herror : evm.error = none)
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ evm.message.calldata.size) (hsize : evm.message.calldata.size < 2 ^ 256)
    -- The run stops with the frame `stopped`.
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped) :
    -- The frame stops,
    stopped.running = false ∧
      -- with the 20 bytes of the CREATE2 address of the salt and the init code,
      ((stopped.error = none ∧ stopped.output = { data := (create2Address evm.message.currentTarget
          (loadWord evm.message.calldata 0 32)
          (evm.message.calldata.extract 32 evm.message.calldata.size)).toArray }) ∨
        -- or with a revert and no data,
        (stopped.error = some .revert ∧ stopped.output = .empty) ∨
        -- or with an exceptional halt, which consumes all its gas.
        ∃ before error, stopped = exceptionalHalt before error) := by
  obtain ⟨aligned, initCode⟩ := grownMemory (message := evm.message) hlong hsize
  obtain ⟨after, reach, reached⟩ := toCreate2 hlong hsize evm
    ⟨hcode, hjumps, rfl, hrunning, herror, hpc, hstack, hmemory⟩
  rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq reach within] at hrun
  have ends : OrHalted (fun stopped => ∃ result, Ends result (create2Address
      evm.message.currentTarget (loadWord evm.message.calldata 0 32)
      (evm.message.calldata.extract 32 evm.message.calldata.size)) stopped) stopped := by
    rcases reached with ⟨_, _, rfl⟩ | atCreate
    · rw [runFrame_of_running_eq_false rfl] at hrun
      cases hrun
      exact .inl ⟨_, _, rfl⟩
    · have ends := atCreate2 hfork aligned atCreate _ hrun
      rwa [initCode] at ends
  rcases ends with ⟨_, _, rfl⟩ | ⟨_, halted, ⟨-, returned⟩ | ⟨-, reverted⟩⟩
  · exact ⟨rfl, .inr (.inr ⟨_, _, rfl⟩)⟩
  · exact ⟨halted, .inl returned⟩
  · exact ⟨halted, .inr (.inl reverted)⟩

/-! ## The success path under one counter

The rules of CREATE2 used here are proved from Berlin to before Glamsterdam.

There the gas of the run is exact; the forks from Constantinople to Istanbul are not covered.
-/

/-- The gas that the factory pays from its start to CREATE2, for call data of at least 32 bytes. -/
def gasBeforeCreate2 (message : Message fork) : Nat :=
  -- PUSH32, CALLDATASIZE, ADD, PUSH1, DUP2, PUSH1 and DUP3: 3 + 2 + 3 + 3 + 3 + 3 + 3.
  20 +
    -- CALLDATACOPY: 3, then 3 a word of init code, then memory grown over the init code.
    (3 + 3 * wordCount (message.calldata.size - 32) +
      memoryGasCost (message.calldata.size - 32)) +
    -- DUP1, CALLDATALOAD, DUP3, DUP3 and CALLVALUE: 3 + 3 + 3 + 3 + 2.
    14

/-- The price of the CREATE2 of the factory: memory already covers the code. -/
def create2Price (fork : Fork) (message : Message fork) : Nat :=
  -- The base price of a creation: 32000, and 12000 from Glamsterdam (EIP-8038).
  createBaseCost fork +
    -- 6 gas a word, to hash the init code, by EIP-1014.
    OPCODE_KECCAK256_PER_WORD * wordCount (message.calldata.size - 32) +
    -- From Shanghai, 2 gas a word of init code, by EIP-3860.
    (if fork ≥ .shapella then initCodeCost (message.calldata.size - 32) else 0)

/-- The gas that the factory pays after CREATE2 to return the new address. -/
def gasToReturn (message : Message fork) : Nat :=
  -- DUP1, ISZERO, ISZERO, PUSH1 and JUMPI: 3 + 3 + 3 + 3 + 10.
  22 +
    -- JUMPDEST, DUP1, DUP3 and MSTORE: 1 + 3 + 3 + 3.
    10 +
    -- MSTORE grows memory to one word only when the init code is empty.
    (if message.calldata.size = 32 then 3 else 0) +
    -- POP, POP, POP, PUSH1, PUSH1 and RETURN: 2 + 2 + 2 + 3 + 3 + 0, in memory already grown.
    12

/-- The gas that the factory pays after CREATE2 to revert with no data. -/
def gasToRevert : Nat :=
  -- DUP1, ISZERO, ISZERO, PUSH1 and JUMPI: 3 + 3 + 3 + 3 + 10.
  22 +
    -- DUP2, DUP3 and REVERT: 3 + 3 + 0, since no data needs memory.
    6

/-- Memory grown over the init code from nothing costs the price of the init code's size. -/
private theorem cost_extendMemory_initCode {message : Message fork}
    (hsize : message.calldata.size < 2 ^ 256) :
    (extendMemory 0 [(0, initCodeSize message)]).cost =
      memoryGasCost (message.calldata.size - 32) := by
  have hn := toNat_initCodeSize hsize
  by_cases zero : initCodeSize message = 0
  · rw [zero, extendMemory_of_length_eq_zero]
    rw [zero] at hn
    rw [← hn]
    rfl
  · have h0 : (0 : U256).toNat = 0 := rfl
    have hpos : 0 < (0 : U256).toNat + (initCodeSize message).toNat := by
      have : (initCodeSize message).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
      omega
    rw [extendMemory_of_lt (by rfl) zero hpos]
    simp only [h0, Nat.zero_add, hn, memoryGasCost_ceil32]
    rfl

/-- Memory before CREATE2 covers the init code in whole words. -/
private theorem size_memoryBeforeCreate {message : Message fork}
    (hsize : message.calldata.size < 2 ^ 256) :
    (memoryBeforeCreate message).size = ceil32 (message.calldata.size - 32) := by
  have hn := toNat_initCodeSize hsize
  -- Memory grows from nothing to the init code rounded up to whole words.
  have grown : (extendMemory 0 [(0, initCodeSize message)]).expandBy =
      ceil32 (message.calldata.size - 32) := by
    by_cases zero : initCodeSize message = 0
    · rw [zero, extendMemory_of_length_eq_zero]
      rw [zero] at hn
      rw [← hn]
      rfl
    · have h0 : (0 : U256).toNat = 0 := rfl
      have hpos : 0 < (0 : U256).toNat + (initCodeSize message).toNat := by
        have : (initCodeSize message).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
        omega
      rw [extendMemory_of_lt (by rfl) zero hpos]
      simp only [h0, Nat.zero_add, hn, Nat.sub_zero]
  -- The copy of the init code fits in it.
  have copied : (bufferBytes message.calldata 32 (message.calldata.size - 32)).size =
      message.calldata.size - 32 := size_bufferBytes _ _ _
  unfold memoryBeforeCreate
  rw [size_memoryWrite_of_fit, size_memoryExtend, grown]
  · exact Nat.zero_add _
  · intro _
    rw [size_memoryExtend, grown, copied]
    have := le_ceil32 (message.calldata.size - 32)
    simp only [ByteArray.size_empty]
    omega

/-! ## Exact runs under every gas meter

The rules of the first part leave the meter out, so they hold for every gas.

The rules below name the meter of each frame, and each opcode pays its price from it.

So a run pays the sum of its prices, under one counter and under the meter of EIP-8037 alike.
-/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The frame runs the factory at `pc`, with each field named and the meter `gas`.

Under one counter, it is the running frame of the factory with these fields. -/
private def AtG (message : Message fork) (pc : Nat) (stack : List U256) (memory : ByteArray)
    (gas : Meter) (state : TransactionState) (substate : Substate) (returnData : ByteArray)
    (evm : Evm fork Meter) : Prop :=
  evm.code = runtimeCode ∧ evm.validJumpDestinations = validJumpDestinations runtimeCode ∧
    evm.message = message ∧ evm.pc = pc ∧ evm.stack.val = stack ∧ evm.memory = memory ∧
    evm.gas = gas ∧ evm.running = true ∧ evm.error = none ∧ evm.output = .empty ∧
    evm.state = state ∧ evm.substate = substate ∧ evm.returnData = returnData

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The frame has stopped with `output` and the meter `gas`, with the revert error or none.

Under one counter, it is the stopped frame with these fields. -/
private def HaltedG (reverted : Bool) (output : ByteArray) (gas : Meter)
    (state : TransactionState) (substate : Substate) (evm : Evm fork Meter) : Prop :=
  evm.running = false ∧ evm.error = (if reverted then some .revert else none) ∧
    evm.output = output ∧ evm.gas = gas ∧ evm.state = state ∧ evm.substate = substate

omit [LawfulGasMeter Meter] in
/-- One opcode at `pc` that pays `cost` from the meter `gas`, which leaves `paid`, gives `Q`. -/
private theorem paysExact {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {byte : UInt8} {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {cost : Nat}
    {Q : Evm fork Meter → Prop}
    -- The byte at `pc` is `byte`.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = byte)
    -- It is the opcode `op`, whose instruction is `run`.
    (decoded : Op.ofByte fork byte = some op) (hrun : instruction fork op = some run)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : op.pureAdmitted = true)
    -- The meter pays the price, which leaves `paid`.
    (hc : GasMeter.charge gas cost = .ok paid)
    -- From each such frame, the instruction pays the price, then gives a frame of `Q`.
    (ran : ∀ evm, AtG message pc stack memory gas state substate returnData evm → ∃ next,
      run evm = (GasMeter.charge evm.gas cost).map next ∧ Q (next paid)) :
    -- Each frame at `pc` steps to a frame of `Q`.
    Hoare fork (AtG message pc stack memory gas state substate returnData) Q := by
  refine Triple.of_step fun evm h => ?_
  obtain ⟨next, hran, hq⟩ := ran evm h
  obtain ⟨hcode, -, -, hpc, -, -, hgas, hrunning, -⟩ := h
  refine ⟨_, Step.of_code hrunning hcode hpc hlt hbyte decoded hrun (fun _ => admitted) ?_, hq⟩
  rw [hran, hgas, hc]
  rfl

omit [LawfulGasMeter Meter] in
/-- PUSHn at `pc`, for `n` from 1, pushes the word `word` of the code. -/
private theorem pushExact {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {n : Fin 33} {byte : UInt8} {word : U256}
    -- The byte at `pc` is `byte`.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = byte)
    -- It is PUSHn, with `n` from 1.
    (decoded : Op.ofByte fork byte = some (.push n)) (hn : n.val ≠ 0)
    -- The bytes after it are the word `word`, and the stack has room for it.
    (hword : pushData runtimeCode pc n = word) (room : stack.length < STACK_LIMIT)
    -- The meter pays the price, which leaves `paid`.
    (hc : GasMeter.charge gas OPCODE_PUSH = .ok paid) :
    -- The frame goes on past the word, with the word pushed and the meter `paid`.
    Hoare fork (AtG message pc stack memory gas state substate returnData)
      (AtG message (pc + (1 + n)) (word :: stack) memory paid state substate returnData) :=
  paysExact hlt hbyte decoded (instruction_push n) rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, by rw [pushN_of_length_lt (by rw [hstack]; exact room), ite_eq_right hn], code, jumps,
        sent, by simp only [hpc], by simp only [code, hpc, hstack, hword], hmemory, rfl, running,
        error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- An instruction at `pc` that reads `word` from the frame pushes it. -/
private theorem readExact {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {byte : UInt8} {op : Op} {cost : Nat}
    {value : Evm fork Meter → U256} {word : U256}
    -- The byte at `pc` is `byte`.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = byte)
    -- It is the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- Its instruction reads `value` of the frame and pushes it.
    (hrun : instruction fork op = some (readFrame cost value))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : op.pureAdmitted = true)
    -- That value is `word` in each frame of `message`.
    (hvalue : ∀ evm, evm.message = message → value evm = word)
    -- The stack has room, and the meter pays the price, which leaves `paid`.
    (room : stack.length < STACK_LIMIT) (hc : GasMeter.charge gas cost = .ok paid) :
    -- The frame goes on with `word` pushed and the meter `paid`.
    Hoare fork (AtG message pc stack memory gas state substate returnData)
      (AtG message (pc + 1) (word :: stack) memory paid state substate returnData) :=
  paysExact hlt hbyte decoded hrun admitted hc
    fun evm ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, readFrame_of_length_lt (by rw [hstack]; exact room), code, jumps, sent,
        by simp only [hpc], by simp only [hstack, hvalue { evm with gas := paid } sent], hmemory,
        rfl, running, error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- DUP(n + 1) at `pc` copies the word `x` at depth `n`. -/
private theorem dupExact {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {n : Fin 16} {byte : UInt8} {x : U256}
    -- The byte at `pc` is `byte`.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = byte)
    -- It is DUP(n + 1), and the word at depth `n` is `x`.
    (decoded : Op.decode byte = some (.dup n)) (hx : stack[n.val]? = some x)
    -- The stack has room, and the meter pays the price, which leaves `paid`.
    (room : stack.length < STACK_LIMIT) (hc : GasMeter.charge gas OPCODE_DUP = .ok paid) :
    -- The frame goes on with `x` pushed and the meter `paid`.
    Hoare fork (AtG message pc stack memory gas state substate returnData)
      (AtG message (pc + 1) (x :: stack) memory paid state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode decoded (Nat.zero_le _)) (instruction_dup n) rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, dupN_of_getElem? (by rw [hstack]; exact hx) (by rw [hstack]; exact room), code, jumps,
        sent, by simp only [hpc], by simp only [hstack], hmemory, rfl, running, error, output, hs,
        hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- POP at `pc` drops the top word. -/
private theorem popExact {message : Message fork} {pc : Nat} {x : U256} {stack : List U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x50)
    (hc : GasMeter.charge gas OPCODE_POP = .ok paid) :
    Hoare fork (AtG message pc (x :: stack) memory gas state substate returnData)
      (AtG message (pc + 1) stack memory paid state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) rfl rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, popStep_cons hstack, code, jumps, sent, by simp only [hpc], rfl, hmemory, rfl, running,
        error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- ADD at `pc` adds the two top words. -/
private theorem additionExact {message : Message fork} {pc : Nat} {x y : U256}
    {stack : List U256} {memory : ByteArray} {gas paid : Meter} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0x01) (hc : GasMeter.charge gas OPCODE_ADD = .ok paid) :
    Hoare fork (AtG message pc (x :: y :: stack) memory gas state substate returnData)
      (AtG message (pc + 1) (add x y :: stack) memory paid state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_add rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, binaryOp_cons hstack, code, jumps, sent, by simp only [hpc], rfl, hmemory, rfl, running,
        error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- ISZERO at `pc` tests the top word. -/
private theorem iszeroExact {message : Message fork} {pc : Nat} {x : U256} {stack : List U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x15)
    (hc : GasMeter.charge gas OPCODE_ISZERO = .ok paid) :
    Hoare fork (AtG message pc (x :: stack) memory gas state substate returnData)
      (AtG message (pc + 1) (isZero x :: stack) memory paid state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_iszero rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, unaryOp_cons hstack, code, jumps, sent, by simp only [hpc], rfl, hmemory, rfl, running,
        error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- JUMPDEST at `pc` only pays. -/
private theorem jumpdestExact {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x5b)
    (hc : GasMeter.charge gas OPCODE_JUMPDEST = .ok paid) :
    Hoare fork (AtG message pc stack memory gas state substate returnData)
      (AtG message (pc + 1) stack memory paid state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_jumpdest rfl hc
    fun evm ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, jumpdestStep_eq evm, code, jumps, sent, by simp only [hpc], hstack, hmemory, rfl,
        running, error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- CALLDATALOAD at `pc` reads the word of the call data at the top offset. -/
private theorem calldataloadExact {message : Message fork} {pc : Nat} {start : U256}
    {stack : List U256} {memory : ByteArray} {gas paid : Meter} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0x35) (hc : GasMeter.charge gas OPCODE_CALLDATALOAD = .ok paid) :
    Hoare fork (AtG message pc (start :: stack) memory gas state substate returnData)
      (AtG message (pc + 1) (loadWord message.calldata start.toNat 32 :: stack) memory paid
        state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_calldataload rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, calldataloadStep_cons hstack, code, jumps, sent, by simp only [hpc],
        by simp only [sent], hmemory, rfl, running, error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- CALLDATACOPY at `pc` copies `size` bytes of the call data from `offset` to `start`. -/
private theorem calldatacopyExact {message : Message fork} {pc : Nat}
    {start offset size : U256} {stack : List U256} {memory : ByteArray} {gas paid : Meter}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- The byte at `pc` is CALLDATACOPY.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x37)
    -- The meter pays its base, 3 gas a word, and the growth of memory, which leaves `paid`.
    (hc : GasMeter.charge gas (OPCODE_CALLDATACOPY_BASE +
      OPCODE_COPY_PER_WORD * wordCount size.toNat +
      (extendMemory memory.size [(start, size)]).cost) = .ok paid) :
    -- From each frame at `pc` with the three operands on top of the stack:
    Hoare fork (AtG message pc (start :: offset :: size :: stack) memory gas state substate
        returnData)
      -- The frame goes on with the bytes copied into memory grown for them, and the meter `paid`.
      (AtG message (pc + 1) stack
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead message.calldata offset.toNat size.toNat).toArray⟩) paid
        state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_calldatacopy rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, by rw [copyToMemory_cons hstack, hmemory], code, jumps, sent, by simp only [hpc], rfl,
        by simp only [sent], rfl, running, error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- MSTORE at `pc` writes the word `value` at `start`. -/
private theorem mstoreExact {message : Message fork} {pc : Nat} {start value : U256}
    {stack : List U256} {memory : ByteArray} {gas paid : Meter} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray}
    -- The byte at `pc` is MSTORE.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x52)
    -- The meter pays its base and the growth of memory, which leaves `paid`.
    (hc : GasMeter.charge gas (OPCODE_MSTORE_BASE + (extendMemory memory.size [(start, 32)]).cost) =
      .ok paid) :
    -- From each frame at `pc` with the two operands on top of the stack:
    Hoare fork (AtG message pc (start :: value :: stack) memory gas state substate returnData)
      -- The frame goes on with the word written into memory grown for it, and the meter `paid`.
      (AtG message (pc + 1) stack
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat (wordBytes value)) paid state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_mstore rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, by rw [mstoreStep_cons hstack, hmemory], code, jumps, sent, by simp only [hpc], rfl, rfl,
        rfl, running, error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- RETURN at `pc` stops with the bytes of memory that the two top words name. -/
private theorem returnExact {message : Message fork} {pc : Nat} {start size : U256}
    {stack : List U256} {memory : ByteArray} {gas paid : Meter} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0xf3)
    (hc : GasMeter.charge gas (extendMemory memory.size [(start, size)]).cost = .ok paid) :
    Spec fork (AtG message pc (start :: size :: stack) memory gas state substate returnData)
      (HaltedG false (returned memory start size) paid state substate) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_return rfl hc
    fun _ ⟨_, _, _, _, hstack, hmemory, _, _, error, _, hs, hss, _⟩ =>
      ⟨_, by rw [returnStep_cons hstack, hmemory], rfl, rfl, error, rfl, rfl,
        hs, hss⟩

omit [LawfulGasMeter Meter] in
/-- From Byzantium, REVERT at `pc` stops with those bytes and the revert error. -/
private theorem revertExact {message : Message fork} {pc : Nat} {start size : U256}
    {stack : List U256} {memory : ByteArray} {gas paid : Meter} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray} (hfork : .byzantium ≤ fork)
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0xfd)
    (hc : GasMeter.charge gas (extendMemory memory.size [(start, size)]).cost = .ok paid) :
    Spec fork (AtG message pc (start :: size :: stack) memory gas state substate returnData)
      (HaltedG true (returned memory start size) paid state substate) :=
  paysExact hlt hbyte (ofByte_of_decode rfl hfork) (instruction_revert hfork) rfl hc
    fun _ ⟨_, _, _, _, hstack, hmemory, _, _, _, _, hs, hss, _⟩ =>
      ⟨_, by
        rw [revertStep_eq, returnStep_cons hstack, hmemory]
        exact (comp_map (f := Except EvmError) _ _ _).symm, rfl, rfl, rfl, rfl,
        rfl, hs, hss⟩

omit [LawfulGasMeter Meter] in
/-- JUMPI at `pc` on the condition 0 goes on to the next opcode. -/
private theorem jumpiZeroExact {message : Message fork} {pc : Nat} {target : U256}
    {stack : List U256} {memory : ByteArray} {gas paid : Meter} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray} (hlt : pc < runtimeCode.size)
    (hbyte : runtimeCode[pc] = 0x57) (hc : GasMeter.charge gas OPCODE_JUMPI = .ok paid) :
    Hoare fork (AtG message pc (target :: 0 :: stack) memory gas state substate returnData)
      (AtG message (pc + 1) stack memory paid state substate returnData) :=
  paysExact hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _)) instruction_jumpi rfl hc
    fun _ ⟨code, jumps, sent, hpc, hstack, hmemory, _, running, error, output, hs, hss, hrd⟩ =>
      ⟨_, jumpiStep_zero hstack, code, jumps, sent, by simp only [hpc], rfl, hmemory, rfl,
        running, error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- JUMPI at `pc` on a condition other than 0 jumps to the jump destination `target`. -/
private theorem jumpiTakenExact {message : Message fork} {pc : Nat} {target condition : U256}
    {stack : List U256} {memory : ByteArray} {gas paid : Meter} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray}
    -- The byte at `pc` is JUMPI, and the condition is not 0.
    (hlt : pc < runtimeCode.size) (hbyte : runtimeCode[pc] = 0x57) (nonzero : condition ≠ 0)
    -- The target is a jump destination of the code.
    (valid : isValidJumpDest (validJumpDestinations runtimeCode) target.toNat = true)
    -- The meter pays the price, which leaves `paid`.
    (hc : GasMeter.charge gas OPCODE_JUMPI = .ok paid) :
    -- From each frame at `pc` with the two operands on top of the stack:
    Hoare fork (AtG message pc (target :: condition :: stack) memory gas state substate
        returnData)
      -- The frame goes on at the target, with the meter `paid`.
      (AtG message target.toNat stack memory paid state substate returnData) := by
  refine Triple.of_step fun evm h => ?_
  obtain ⟨code, jumps, sent, hpc, hstack, hmemory, hgas, running, error, output, hs, hss, hrd⟩ :=
    h
  have hjump := jumpiStep_of_isValidJumpDest hstack nonzero (by rw [hgas]; exact hc)
    (by rw [jumps]; exact valid)
  exact ⟨_, Step.of_code running code hpc hlt hbyte (ofByte_of_decode rfl (Nat.zero_le _))
    instruction_jumpi (fun _ => rfl) hjump, code, jumps, sent, rfl, rfl, hmemory, rfl, running,
    error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- When each price comes out of execution gas, a list of prices costs their sum. -/
private theorem foldlM_charge (meter : Nat → Meter)
    (pay : ∀ gas cost, cost ≤ gas → GasMeter.charge (meter gas) cost = .ok (meter (gas - cost)))
    (costs : List Nat) {gas : Nat} (h : costs.sum ≤ gas) :
    costs.foldlM GasMeter.charge (meter gas) = .ok (meter (gas - costs.sum)) := by
  induction costs generalizing gas with
  | nil => rfl
  | cons cost costs ih =>
    rw [List.sum_cons] at h
    rw [List.foldlM_cons, pay gas cost (by omega)]
    show costs.foldlM GasMeter.charge (meter (gas - cost)) = _
    rw [ih (by omega), List.sum_cons, Nat.sub_sub]

omit [LawfulGasMeter Meter] in
/-- A list of prices that one counter pays in turn costs their sum. -/
private theorem foldlM_charge_nat (costs : List Nat) {gas : Nat} (h : costs.sum ≤ gas) :
    costs.foldlM GasMeter.charge gas = .ok (gas - costs.sum) :=
  foldlM_charge id (fun _ _ enough => ite_eq_right (Nat.not_lt.mpr enough)) costs h

omit [LawfulGasMeter Meter] in
/-- A list of prices that the meter of EIP-8037 pays in turn takes their sum from its gas left. -/
private theorem foldlM_charge_stateGas (costs : List Nat) {meter : StateGasMeter}
    (h : costs.sum ≤ meter.gasLeft) :
    costs.foldlM GasMeter.charge meter =
      .ok { meter with gasLeft := meter.gasLeft - costs.sum } :=
  foldlM_charge (fun gas => { meter with gasLeft := gas })
    (fun _ _ enough => ite_eq_right (Nat.not_lt.mpr enough)) costs h

omit [LawfulGasMeter Meter] in
/-- In a frame transaction the opcodes around CREATE2 leave the state gas pool intact. -/
private theorem foldlM_charge_frameGas (costs : List Nat) {meter : FrameGasMeter}
    (h : costs.sum ≤ meter.gasLeft) :
    costs.foldlM GasMeter.charge meter =
      .ok { meter with gasLeft := meter.gasLeft - costs.sum } :=
  foldlM_charge (fun gas => { meter with gasLeft := gas })
    (fun _ _ enough => ite_eq_right (Nat.not_lt.mpr enough)) costs h

/-- The prices of the opcodes from the start to CREATE2, in turn. -/
private def pricesToCreate2 (message : Message fork) : List Nat :=
  -- PUSH32, CALLDATASIZE, ADD, PUSH1, DUP2, PUSH1 and DUP3.
  [OPCODE_PUSH, OPCODE_CALLDATASIZE, OPCODE_ADD, OPCODE_PUSH, OPCODE_DUP, OPCODE_PUSH, OPCODE_DUP,
    -- CALLDATACOPY: its base, 3 a word of init code, and memory grown over it from nothing.
    OPCODE_CALLDATACOPY_BASE + OPCODE_COPY_PER_WORD * wordCount (initCodeSize message).toNat +
      (extendMemory ByteArray.empty.size [(0, initCodeSize message)]).cost,
    -- DUP1, CALLDATALOAD, DUP3, DUP3 and CALLVALUE.
    OPCODE_DUP, OPCODE_CALLDATALOAD, OPCODE_DUP, OPCODE_DUP, OPCODE_CALLVALUE]

/-- The prices of the return of the address after CREATE2, with `grow` the growth for MSTORE. -/
private def pricesToReturn (grow : Nat) : List Nat :=
  -- DUP1, ISZERO, ISZERO, PUSH1 and JUMPI.
  [OPCODE_DUP, OPCODE_ISZERO, OPCODE_ISZERO, OPCODE_PUSH, OPCODE_JUMPI,
    -- JUMPDEST, DUP1, DUP3 and MSTORE.
    OPCODE_JUMPDEST, OPCODE_DUP, OPCODE_DUP, OPCODE_MSTORE_BASE + grow,
    -- POP, POP, POP, PUSH1, PUSH1 and RETURN, in memory already grown.
    OPCODE_POP, OPCODE_POP, OPCODE_POP, OPCODE_PUSH, OPCODE_PUSH, 0]

/-- The prices of the revert with no data after CREATE2. -/
private def pricesToRevert : List Nat :=
  -- DUP1, ISZERO, ISZERO, PUSH1, JUMPI, DUP2, DUP3 and REVERT, which needs no memory.
  [OPCODE_DUP, OPCODE_ISZERO, OPCODE_ISZERO, OPCODE_PUSH, OPCODE_JUMPI, OPCODE_DUP, OPCODE_DUP, 0]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The prices from the start to CREATE2 add up to the gas paid before CREATE2. -/
private theorem sum_pricesToCreate2 {message : Message fork}
    (hsize : message.calldata.size < 2 ^ 256) :
    (pricesToCreate2 message).sum = gasBeforeCreate2 message := by
  have hcopy : (extendMemory ByteArray.empty.size [(0, initCodeSize message)]).cost =
      memoryGasCost (message.calldata.size - 32) := cost_extendMemory_initCode hsize
  simp only [pricesToCreate2, List.sum_cons, List.sum_nil, hcopy, toNat_initCodeSize hsize,
    gasBeforeCreate2]
  simp only [OPCODE_PUSH, OPCODE_CALLDATASIZE, OPCODE_ADD, OPCODE_DUP, OPCODE_CALLDATACOPY_BASE,
    OPCODE_COPY_PER_WORD, OPCODE_CALLDATALOAD, OPCODE_CALLVALUE, VERY_LOW, BASE]
  omega

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The prices of the return add up to the gas that the factory pays to return the address. -/
private theorem sum_pricesToReturn {message : Message fork} :
    (pricesToReturn (if message.calldata.size = 32 then 3 else 0)).sum = gasToReturn message := by
  simp only [pricesToReturn, List.sum_cons, List.sum_nil, gasToReturn]
  simp only [OPCODE_PUSH, OPCODE_ISZERO, OPCODE_JUMPI, OPCODE_JUMPDEST, OPCODE_DUP,
    OPCODE_MSTORE_BASE, OPCODE_POP, VERY_LOW, BASE, HIGH]
  omega

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The prices of the revert add up to the gas that the factory pays to revert. -/
private theorem sum_pricesToRevert : pricesToRevert.sum = gasToRevert := rfl

omit [LawfulGasMeter Meter] in
/-- From pc 0 to CREATE2 at pc 47: the operands, the init code, and the meter after the prices. -/
private theorem toCreate2Exact {message : Message fork} {gas paid : Meter}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The meter pays the prices in turn, which leaves `paid`.
    (hc : (pricesToCreate2 message).foldlM GasMeter.charge gas = .ok paid) :
    -- From the start, the run reaches CREATE2 with its operands and the init code in memory.
    Hoare fork (AtG message 0 [] .empty gas state substate returnData)
      (AtG message 47 [message.value, 0, initCodeSize message, loadWord message.calldata 0 32, 0,
        initCodeSize message] (memoryBeforeCreate message) paid state substate returnData) := by
  have decode := fun {byte : UInt8} {op : Op} (h : Op.decode byte = some op)
      (since : op.since = .frontier) =>
    ofByte_of_decode (fork := fork) h (since ▸ Nat.zero_le _)
  simp only [pricesToCreate2, List.foldlM_cons, List.foldlM_nil] at hc
  obtain ⟨g1, c1, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g2, c2, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g3, c3, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g4, c4, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g5, c5, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g6, c6, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g7, c7, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g8, c8, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g9, c9, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g10, c10, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g11, c11, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g12, c12, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g13, c13, hc⟩ := Base.bind_ok_iff.mp hc
  cases hc
  -- PUSH32 `2^256 - 32`, CALLDATASIZE and ADD leave the size of the init code.
  refine Triple.seq (pushExact (n := 32) (byte := 0x7f) (by decide) rfl (decode rfl rfl)
    (word := BitVec.ofNat 256 (2 ^ 256 - 32)) (by decide) (by decide) (by decide) c1) ?_
  refine Triple.seq (readExact (op := .calldatasize) (byte := 0x36) (by decide) rfl
    (decode rfl rfl) rfl rfl (word := BitVec.ofNat 256 message.calldata.size)
    (fun _ h => by rw [h])
    (by simp [STACK_LIMIT]) c2) ?_
  refine Triple.seq (additionExact (by decide) rfl c3) ?_
  rw [add_eq_initCodeSize hlong hsize]
  -- PUSH1 0, DUP2, PUSH1 32, DUP3 and CALLDATACOPY copy the init code to offset 0.
  refine Triple.seq (pushExact (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl)
    (word := 0) (by decide) (by decide) (by simp [STACK_LIMIT]) c4) ?_
  refine Triple.seq (dupExact (n := 1) (byte := 0x81) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c5) ?_
  refine Triple.seq (pushExact (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl)
    (word := 32) (by decide) (by decide) (by simp [STACK_LIMIT]) c6) ?_
  refine Triple.seq (dupExact (n := 2) (byte := 0x82) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c7) ?_
  refine Triple.seq (calldatacopyExact (by decide) rfl c8) ?_
  have memory : memoryWrite (memoryExtend .empty
      (extendMemory ByteArray.empty.size [(0, initCodeSize message)]).expandBy) (0 : U256).toNat
      ⟨(bufferRead message.calldata (32 : U256).toNat (initCodeSize message).toNat).toArray⟩ =
      memoryBeforeCreate message := by
    rw [← bufferBytes_eq, toNat_initCodeSize hsize]
    rfl
  rw [memory]
  -- DUP1 and CALLDATALOAD read the salt, then DUP3, DUP3 and CALLVALUE end the operands.
  refine Triple.seq (dupExact (n := 0) (byte := 0x80) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c9) ?_
  refine Triple.seq (calldataloadExact (by decide) rfl c10) ?_
  refine Triple.seq (dupExact (n := 2) (byte := 0x82) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c11) ?_
  refine Triple.seq (dupExact (n := 2) (byte := 0x82) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c12) ?_
  exact readExact (op := .callvalue) (byte := 0x34) (by decide) rfl (decode rfl rfl) rfl rfl
    (word := message.value) (fun _ h => by rw [h]) (by simp [STACK_LIMIT]) c13

omit [LawfulGasMeter Meter] in
/-- From pc 48, with an address other than 0 on top: return its 20 bytes, after the prices. -/
private theorem returnsExact {message : Message fork} {size : U256} {memory : ByteArray}
    {gas paid : Meter} {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    {address : Address}
    -- The word of the address is not 0, and memory holds whole words.
    (nonzero : address.toU256 ≠ 0) (aligned : memory.size % 32 = 0)
    -- The meter pays the prices in turn, with the growth of memory for the word, leaving `paid`.
    (hc : (pricesToReturn (extendMemory memory.size [(0, 32)]).cost).foldlM GasMeter.charge gas =
      .ok paid) :
    -- The run returns the 20 bytes of the address, with the meter `paid`.
    Spec fork (AtG message 48 [address.toU256, 0, size] memory gas state substate returnData)
      (HaltedG false { data := address.toArray } paid state substate) := by
  have decode := fun {byte : UInt8} {op : Op} (h : Op.decode byte = some op)
      (since : op.since = .frontier) =>
    ofByte_of_decode (fork := fork) h (since ▸ Nat.zero_le _)
  have twice : isZero (isZero address.toU256) ≠ 0 := fun h => nonzero ((isZero_isZero _).mp h)
  simp only [pricesToReturn, List.foldlM_cons, List.foldlM_nil] at hc
  obtain ⟨g1, c1, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g2, c2, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g3, c3, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g4, c4, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g5, c5, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g6, c6, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g7, c7, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g8, c8, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g9, c9, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g10, c10, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g11, c11, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g12, c12, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g13, c13, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g14, c14, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g15, c15, hc⟩ := Base.bind_ok_iff.mp hc
  cases hc
  -- DUP1, ISZERO, ISZERO, PUSH1 57 and JUMPI jump to 57 on a word other than 0.
  refine Triple.seq (dupExact (n := 0) (byte := 0x80) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c1) ?_
  refine Triple.seq (iszeroExact (by decide) rfl c2) ?_
  refine Triple.seq (iszeroExact (by decide) rfl c3) ?_
  refine Triple.seq (pushExact (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl)
    (word := 57) (by decide) (by decide) (by simp [STACK_LIMIT]) c4) ?_
  refine Triple.seq (jumpiTakenExact (by decide) rfl twice (by decide) c5) ?_
  -- JUMPDEST, DUP1, DUP3 and MSTORE store the word of the address at 0.
  refine Triple.seq (jumpdestExact (by decide) rfl c6) ?_
  refine Triple.seq (dupExact (n := 0) (byte := 0x80) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c7) ?_
  refine Triple.seq (dupExact (n := 2) (byte := 0x82) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c8) ?_
  refine Triple.seq (mstoreExact (by decide) rfl c9) ?_
  -- POP three times, PUSH1 20, PUSH1 12 and RETURN return the 20 low bytes of the word.
  refine Triple.seq (popExact (by decide) rfl c10) ?_
  refine Triple.seq (popExact (by decide) rfl c11) ?_
  refine Triple.seq (popExact (by decide) rfl c12) ?_
  refine Triple.seq (pushExact (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl)
    (word := 20) (by decide) (by decide) (by simp [STACK_LIMIT]) c13) ?_
  refine Triple.seq (pushExact (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl)
    (word := 12) (by decide) (by decide) (by simp [STACK_LIMIT]) c14) ?_
  -- Memory holds the stored word, so the return of its 20 low bytes grows nothing.
  have word : (wordBytes address.toU256).size = 32 := Vector.size_toArray _
  have fit : (0 : U256).toNat + (wordBytes address.toU256).size ≤
      memory.size + (extendMemory memory.size [(0, 32)]).expandBy := by
    have := le_ceil32_add_expandBy memory.size [(0, 32)] (0, 32) (List.mem_singleton_self _)
      (by decide)
    rw [ceil32_of_mod aligned] at this
    rw [word]
    exact this
  have free : (extendMemory (memoryWrite (memoryExtend memory
      (extendMemory memory.size [(0, 32)]).expandBy) (0 : U256).toNat
      (wordBytes address.toU256)).size [(12, 20)]).cost = 0 := by
    rw [extendMemory_of_le]
    rw [size_memoryWrite_of_fit (fun _ => by rw [size_memoryExtend]; exact fit),
      size_memoryExtend]
    rw [word] at fit
    exact fit
  refine Spec.consequence (returnExact (by decide) rfl (by rw [free]; exact c15))
    (fun _ h => h) ?_
  rintro evm ⟨stopped, error, output, hg, hs, hss⟩
  exact ⟨stopped, error, output.trans (returned_address aligned), hg, hs, hss⟩

omit [LawfulGasMeter Meter] in
/-- From pc 48, with 0 on top: revert with no data, after the prices. -/
private theorem revertsExact (hfork : .byzantium ≤ fork) {message : Message fork} {size : U256}
    {memory : ByteArray} {gas paid : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray}
    -- The meter pays the prices in turn, which leaves `paid`.
    (hc : pricesToRevert.foldlM GasMeter.charge gas = .ok paid) :
    Spec fork (AtG message 48 [0, 0, size] memory gas state substate returnData)
      (HaltedG true .empty paid state substate) := by
  have decode := fun {byte : UInt8} {op : Op} (h : Op.decode byte = some op)
      (since : op.since = .frontier) =>
    ofByte_of_decode (fork := fork) h (since ▸ Nat.zero_le _)
  simp only [pricesToRevert, List.foldlM_cons, List.foldlM_nil] at hc
  obtain ⟨g1, c1, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g2, c2, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g3, c3, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g4, c4, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g5, c5, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g6, c6, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g7, c7, hc⟩ := Base.bind_ok_iff.mp hc
  obtain ⟨g8, c8, hc⟩ := Base.bind_ok_iff.mp hc
  cases hc
  -- DUP1, ISZERO, ISZERO, PUSH1 57 and JUMPI go on to the next opcode on 0.
  refine Triple.seq (dupExact (n := 0) (byte := 0x80) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c1) ?_
  refine Triple.seq (iszeroExact (by decide) rfl c2) ?_
  refine Triple.seq (iszeroExact (by decide) rfl c3) ?_
  refine Triple.seq (pushExact (n := 1) (byte := 0x60) (by decide) rfl (decode rfl rfl)
    (word := 57) (by decide) (by decide) (by simp [STACK_LIMIT]) c4) ?_
  refine Triple.seq (jumpiZeroExact (by decide) rfl c5) ?_
  -- DUP2, DUP3 and REVERT revert with the 0 bytes from 0.
  refine Triple.seq (dupExact (n := 1) (byte := 0x81) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c6) ?_
  refine Triple.seq (dupExact (n := 2) (byte := 0x82) (by decide) rfl rfl rfl
    (by simp [STACK_LIMIT]) c7) ?_
  refine Spec.consequence (revertExact hfork (by decide) rfl
    (by rw [extendMemory_of_length_eq_zero]; exact c8)) (fun _ h => h) ?_
  rintro evm ⟨stopped, error, output, hg, hs, hss⟩
  refine ⟨stopped, error, ?_, hg, hs, hss⟩
  rw [output, returned]
  unfold memoryReadBytes
  exact ite_eq_left (by decide)

omit [LawfulGasMeter Meter] in
/-- From pc 48, after CREATE2: return an address other than 0, or revert, after the prices. -/
private theorem endsExact (hbyz : .byzantium ≤ fork) {message : Message fork} {succeeded : Bool}
    {address : Address} {size : U256} {memory : ByteArray} {gas returned reverted : Meter}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- The call data holds the 32 bytes of the salt.
    (hlong : 32 ≤ message.calldata.size)
    -- Memory holds the init code in whole words.
    (hmemory : memory.size = ceil32 (message.calldata.size - 32))
    -- The meter pays the prices of the return, which leaves `returned`.
    (hreturn : (pricesToReturn (if message.calldata.size = 32 then 3 else 0)).foldlM
      GasMeter.charge gas = .ok returned)
    -- The meter pays the prices of the revert, which leaves `reverted`.
    (hrevert : pricesToRevert.foldlM GasMeter.charge gas = .ok reverted) :
    -- CREATE2 left the address on success, and 0 otherwise.
    Spec fork (AtG message 48 ((if succeeded then address.toU256 else 0) :: [0, size])
        memory gas state substate returnData)
      fun stopped => if succeeded ∧ address.toU256 ≠ 0 then
          HaltedG false { data := address.toArray } returned state substate stopped
        else HaltedG true .empty reverted state substate stopped := by
  have aligned : memory.size % 32 = 0 := by rw [hmemory]; exact ceil32_mod _
  -- MSTORE grows memory to one word only when it is empty.
  have hstore : (extendMemory memory.size [(0, 32)]).cost =
      if message.calldata.size = 32 then 3 else 0 := by
    rw [hmemory]
    by_cases h32 : message.calldata.size = 32
    · rw [ite_eq_left h32, h32]
      decide
    · rw [ite_eq_right h32, extendMemory_of_le]
      have := le_ceil32 (message.calldata.size - 32)
      have := ceil32_mod (message.calldata.size - 32)
      show 0 + 32 ≤ _
      omega
  by_cases ok : succeeded = true ∧ address.toU256 ≠ 0
  · -- On success at an address other than 0, the factory returns it.
    rw [ite_eq_left ok.1]
    refine Spec.consequence (returnsExact ok.2 aligned (by rw [hstore]; exact hreturn))
      (fun _ h => h) ?_
    intro stopped h
    rw [ite_eq_left ok]
    exact h
  · -- Otherwise the word is 0, and the factory reverts.
    have zero : (if succeeded then address.toU256 else 0) = 0 := by
      by_cases hs : succeeded = true
      · rw [ite_eq_left hs]
        exact Classical.not_not.mp fun h => ok ⟨hs, h⟩
      · rw [ite_eq_right hs]
    rw [zero]
    refine Spec.consequence (revertsExact hbyz hrevert) (fun _ h => h) ?_
    intro stopped h
    rw [ite_eq_right ok]
    exact h

/-- From pc 0 to CREATE2 at pc 47 under one counter: the operands, the init code and the gas. -/
private theorem toCreate2At {message : Message fork} {gas : Nat} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray}
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The frame holds the gas of the run to CREATE2.
    (hgas : gasBeforeCreate2 message ≤ gas) :
    -- From the start, the run reaches CREATE2 with its operands and the init code in memory.
    Hoare fork (At runtimeCode message 0 [] .empty gas state substate returnData)
      (At runtimeCode message 47 [message.value, 0, initCodeSize message,
        loadWord message.calldata 0 32, 0, initCodeSize message] (memoryBeforeCreate message)
        (gas - gasBeforeCreate2 message) state substate returnData) := by
  have paid := foldlM_charge_nat (pricesToCreate2 message) (by rwa [sum_pricesToCreate2 hsize])
  rw [sum_pricesToCreate2 hsize] at paid
  exact toCreate2Exact hlong hsize paid

/-- From pc 48 under one counter, after CREATE2: return an address other than 0, or revert. -/
private theorem endsAt (hbyz : .byzantium ≤ fork) {message : Message fork} {succeeded : Bool}
    {address : Address} {size : U256} {memory : ByteArray} {gas : Nat} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray}
    -- The call data holds the 32 bytes of the salt.
    (hlong : 32 ≤ message.calldata.size)
    -- Memory holds the init code in whole words.
    (hmemory : memory.size = ceil32 (message.calldata.size - 32))
    -- The frame holds the gas of the return.
    (hgas : gasToReturn message ≤ gas) :
    -- CREATE2 left the address on success, and 0 otherwise.
    Spec fork (At runtimeCode message 48 ((if succeeded then address.toU256 else 0) :: [0, size])
        memory gas state substate returnData)
      fun stopped => if succeeded ∧ address.toU256 ≠ 0 then
          Halted false { data := address.toArray } (gas - gasToReturn message) state substate
            stopped
        else Halted true .empty (gas - gasToRevert) state substate stopped := by
  have returned := foldlM_charge_nat
    (pricesToReturn (if message.calldata.size = 32 then 3 else 0)) (by rwa [sum_pricesToReturn])
  rw [sum_pricesToReturn] at returned
  have reverted := foldlM_charge_nat (gas := gas) pricesToRevert (by
    rw [sum_pricesToRevert]
    unfold gasToReturn at hgas
    unfold gasToRevert
    omega)
  rw [sum_pricesToRevert] at reverted
  exact endsExact hbyz hlong hmemory returned reverted

/-- From Berlin to before Glamsterdam, the factory runs CREATE2, then returns or reverts. -/
theorem specUnder_create2
    -- The fork is Berlin or later, and before Glamsterdam, as the rule of CREATE2 asks.
    (hfork : .berlin ≤ fork) (hglam : fork < .glamsterdam)
    -- The assumption on the frame that ends the creation, and the message of the factory.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop} {message : Message fork}
    -- The gas, the state, the substate and the return data of the frame.
    {gas : Nat} {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·))
    -- The factory holds the value of the call.
    (hbal : message.value ≤ (state.getAccount message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The CREATE2 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable (create2Address message.currentTarget
      (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size)) = true)
    -- The gas covers the run to CREATE2, its price, and 64 times the run after it.
    (hgas : gasBeforeCreate2 message + create2Price fork message + 64 * gasToReturn message ≤ gas) :
    -- `address` is the CREATE2 address of the factory, the salt and the init code.
    let address := create2Address message.currentTarget (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size)
    -- `left` is the gas left once CREATE2 is paid.
    let left := gas - (gasBeforeCreate2 message + create2Price fork message)
    -- Under the assumption, the frame of the factory at its start runs to a stopped frame.
    SpecUnder fork callee (At runtimeCode message 0 [] .empty gas state substate returnData)
      -- Some frame `caller`, message `msg` and frame `child` that ends it meet the assumption.
      fun stopped => ∃ caller msg child, callee caller msg child ∧
        -- That frame holds at most the gas of the message.
        child.gas ≤ msg.gas ∧
        -- The state of the factory has its nonce grown, after the reads of both accounts.
        ((state.recordAccountRead message.currentTarget).recordAccountRead address).incrementNonce
          fork message.currentTarget = .ok caller.state ∧
        -- The creation accesses the new address, by EIP-2929.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert address } ∧
        -- The factory passes on all but one 64th of the gas left, by EIP-150.
        msg.gas = left - left / 64 ∧
        -- The message comes from the factory.
        msg.caller = message.currentTarget ∧
        -- It has no target.
        msg.target = none ∧
        -- It runs at the new address.
        msg.currentTarget = address ∧
        -- It has no code address.
        msg.codeAddress = none ∧
        -- Its code is the call data past the salt.
        msg.code = message.calldata.extract 32 message.calldata.size ∧
        -- It has no data.
        msg.calldata = .empty ∧
        -- It carries the value of the call.
        msg.value = message.value ∧
        -- It is one frame deeper.
        msg.depth = message.depth + 1 ∧
        -- It is not static.
        msg.isStatic = false ∧
        -- When the creation succeeds at an address other than 0, the factory returns it.
        if child.error.isNone ∧ address.toU256 ≠ 0 then
          Halted false { data := address.toArray } (left / 64 + child.gas - gasToReturn message)
            (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
            stopped
        -- Otherwise it reverts with no data.
        else
          Halted true .empty (left / 64 + child.gas - gasToRevert)
            (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
            stopped := by
  intro address left
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have hn := toNat_initCodeSize hsize
  have hwords :
      wordCount (initCodeSize message).toNat = wordCount (message.calldata.size - 32) := by
    rw [hn]
  obtain ⟨aligned, initCode⟩ := grownMemory hlong hsize
  -- Memory before CREATE2 already covers the init code, so CREATE2 grows nothing.
  have covered : extendMemory (memoryBeforeCreate message).size [(0, initCodeSize message)] =
      { cost := 0, expandBy := 0 } :=
    extendMemory_of_le (by
      rw [size_memoryBeforeCreate hsize, hn]
      have := le_ceil32 (message.calldata.size - 32)
      have h0 : (0 : U256).toNat = 0 := rfl
      omega)
  have free : (extendMemory (memoryBeforeCreate message).size
      [(0, initCodeSize message)]).cost = 0 := by rw [covered]
  -- The run reaches CREATE2 with the operands, the init code and the gas left.
  refine SpecUnder.seq (HoareUnder.of_hoare (toCreate2At hlong hsize (by omega))) ?_
  -- CREATE2 sends the creation, and the factory resumes with the new address or 0.
  refine SpecUnder.seq (create2With hfork hglam (by decide) (by decide) hstatic
    (by rw [hn]; exact hinit) hbal hnonce hdepth (by rw [initCode]; rfl) hdeploy
    (by rw [hwords, hn, free]; unfold create2Price gasToReturn at hgas; omega)) ?_
  -- What is left is the end of the run from each resumed frame, which sends no message.
  intro bound runChild meets evm ⟨caller, msg, child, hcallee, hle, hstate, hsub, hmg, hcaller,
    htarget, hcur, hcodeaddr, hcode, hdata, hvalue, hdepth', hstatic', hat⟩ within
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have h6 : OPCODE_KECCAK256_PER_WORD = 6 := rfl
  have hleft : left = gas - (gasBeforeCreate2 message + create2Price fork message) := rfl
  unfold create2Price at hleft
  rw [createMessageGas_of_tangerineWhistle htw, hwords, hn, free] at hmg hat
  -- Memory after CREATE2 covers the init code in whole words.
  have hgrown : (memoryExtend (memoryBeforeCreate message) (extendMemory
      (memoryBeforeCreate message).size [(0, initCodeSize message)]).expandBy).size =
      ceil32 (message.calldata.size - 32) := by
    rw [size_memoryExtend, covered, size_memoryBeforeCreate hsize]
    rfl
  -- The factory gets back one 64th of the gas left, and the gas that the creation leaves.
  refine (SpecUnder.of_spec (callee := callee) (Spec.consequence
    (endsAt hbyz hlong hgrown (by unfold create2Price at hgas; omega)) (fun _ h => h) ?_)) bound
    runChild meets evm hat within
  intro stopped ended
  refine ⟨caller, msg, child, hcallee, hle, hstate, hsub, by rw [hmg]; omega, hcaller, htarget,
    hcur, hcodeaddr, hcode.trans initCode, hdata, hvalue, hdepth', hstatic', ?_⟩
  by_cases ok : child.error.isNone = true ∧ address.toU256 ≠ 0
  · rw [ite_eq_left ok] at ended ⊢
    obtain ⟨stopped', error, output, hg, hs, hss⟩ := ended
    exact ⟨stopped', error, output, by rw [hg]; omega, hs, hss⟩
  · rw [ite_eq_right ok] at ended ⊢
    obtain ⟨stopped', error, output, hg, hs, hss⟩ := ended
    exact ⟨stopped', error, output, by rw [hg]; omega, hs, hss⟩

/-- From Berlin to before Glamsterdam, a factory call whose creation deposits code returns. -/
theorem runFrame_deploys
    -- The fork is Berlin or later, and before Glamsterdam.
    (hfork : .berlin ≤ fork) (hglam : fork < .glamsterdam)
    -- The message of the call, the fields of its frame, and the code that the creation deposits.
    {message : Message fork} {gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData code : ByteArray} {address : Address}
    -- The frame runs at the address of the factory; its code in the state is out of scope.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·))
    -- The factory holds the value of the call.
    (hbal : message.value ≤ (state.getAccount FACTORY_ADDRESS).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- `address` is the CREATE2 address of the factory, the salt and the init code.
    (haddress : create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) = address)
    -- It holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable address = true)
    -- Its word is not 0: on a word of 0, the factory reverts even after a successful creation.
    (hzero : address.toU256 ≠ 0)
    -- The gas covers the run to CREATE2, its price, and 64 times the run after it.
    --
    -- So the one 64th of the gas left that the factory keeps pays for the return.
    (hgas : gasBeforeCreate2 message + create2Price fork message + 64 * gasToReturn message ≤ gas)
    -- The creation that CREATE2 sends deposits `code`: each field of its message is fixed below.
    (deposits : ∀ (msg : Message fork) (created : TransactionState),
      -- The message runs in the block of the call.
      msg.blockEnv = message.blockEnv →
      -- It runs in the transaction of the call.
      msg.txEnv = message.txEnv →
      -- It comes from the factory.
      msg.caller = FACTORY_ADDRESS →
      -- It has no target.
      msg.target = none →
      -- It runs at the CREATE2 address.
      msg.currentTarget = address →
      -- It has all but one 64th of the gas left once CREATE2 is paid.
      msg.gas = (gas - (gasBeforeCreate2 message + create2Price fork message)) -
        (gas - (gasBeforeCreate2 message + create2Price fork message)) / 64 →
      -- It has no reservoir.
      msg.reservoir = 0 →
      -- It carries the value of the call.
      msg.value = message.value →
      -- It moves that value.
      msg.shouldTransferValue = true →
      -- Its code is the call data past the salt.
      msg.code = message.calldata.extract 32 message.calldata.size →
      -- It has no data.
      msg.calldata = .empty →
      -- It has no code address.
      msg.codeAddress = none →
      -- It is one frame deeper.
      msg.depth = message.depth + 1 →
      -- It is not static.
      msg.isStatic = false →
      -- It runs the precompiles.
      msg.disablePrecompiles = false →
      -- It is no CALLCODE.
      msg.isCallCode = false →
      -- It starts from the state of the factory with its nonce grown, after the reads.
      ((state.recordAccountRead FACTORY_ADDRESS).recordAccountRead address).incrementNonce fork
        FACTORY_ADDRESS = .ok created →
      -- The creation then ends with no error, and the new account holds `code`.
      ∃ ended, processCreateMessage (Meter := Nat) fork msg created
          ({ substate with accessedAddresses := substate.accessedAddresses.insert address } :
            Substate).child = .ok ended ∧
        ended.val.error = none ∧ ended.val.state.getAccountCode address = .ok code)
    -- The bound on the gas of messages, and a frame of the factory.
    {bound : Nat} {evm : Evm fork Nat}
    -- The frame is at the start of the factory, with the fields above.
    (hat : At runtimeCode message 0 [] .empty gas state substate returnData evm)
    -- Its gas is within the bound.
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run of the frame, with the runner of the interpreter, stops with a frame `stopped`.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      -- It has stopped.
      stopped.running = false ∧
      -- It has no error.
      stopped.error = none ∧
      -- It returns the 20 bytes of the CREATE2 address.
      stopped.output = { data := address.toArray } ∧
      -- The account at that address holds `code`.
      stopped.state.getAccountCode address = .ok code := by
  subst haddress
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have h6 : OPCODE_KECCAK256_PER_WORD = 6 := rfl
  have hn := toNat_initCodeSize hsize
  have hwords :
      wordCount (initCodeSize message).toNat = wordCount (message.calldata.size - 32) := by
    rw [hn]
  obtain ⟨-, initCode⟩ := grownMemory hlong hsize
  have covered : extendMemory (memoryBeforeCreate message).size [(0, initCodeSize message)] =
      { cost := 0, expandBy := 0 } :=
    extendMemory_of_le (by
      rw [size_memoryBeforeCreate hsize, hn]
      have := le_ceil32 (message.calldata.size - 32)
      have h0 : (0 : U256).toNat = 0 := rfl
      omega)
  have free : (extendMemory (memoryBeforeCreate message).size
      [(0, initCodeSize message)]).cost = 0 := by rw [covered]
  unfold create2Price gasToReturn at hgas
  -- The run reaches CREATE2 at pc 47.
  obtain ⟨mid, reach, hcode, hjumps, hmessage, hpc, hstack, hmemory, hgasMid, hrunning, herror,
      houtput, hstate, hsubstate, -⟩ := toCreate2At hlong hsize (by omega) evm hat
  rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq reach within]
  -- CREATE2 sends the creation of the init code at the CREATE2 address.
  obtain ⟨caller, msg, created, c1, c2, c3, c4, c5, c6, c7, c8, c9, co, c10, c11, m1, m2, m3, m4,
      m5, m6, m7, m8, m9, m10⟩ :=
    createStep_child hfork hglam (scheme := .create2 (loadWord message.calldata 0 32))
      (value := message.value) (start := 0) (size := initCodeSize message)
      (rest := [0, initCodeSize message]) hstack (by rw [hmessage]; exact hstatic)
      (by rw [hn]; exact hinit) (by rw [hstate, hmessage, hfactory]; exact hbal)
      (by rw [hstate, hmessage, hfactory]; exact hnonce) (by rw [hmessage]; exact hdepth)
      (by rw [hmessage, hmemory, initCode, hfactory]; rfl) (by rw [hstate]; exact hdeploy)
      (by
        show createBaseCost fork + OPCODE_KECCAK256_PER_WORD * wordCount _ + _ + _ ≤ _
        rw [hmemory, hgasMid, hwords, hn, free]
        omega)
  have sent : step fork mid = .ok (.child caller msg (resumeCreate fork caller 0
      (create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size)))) := by
    rw [step_of_messageInstruction (by rw [hcode, hpc]; decide)
      (by simp only [hcode, hpc]; exact ofByte_of_decode rfl (Nat.le_trans (by decide) hfork))
      instruction_create2 (messageInstruction_create2 (Nat.le_trans (by decide) hfork))
      (fun _ => rfl)]
    exact created
  -- The creation deposits `code`, by the hypothesis on its message.
  simp only [CreateScheme.kind, CreateKind.hashCost] at m1 c7
  rw [createMessageGas_of_tangerineWhistle htw, hmemory, hgasMid, hwords, hn, free] at m1 c7
  rw [hsubstate] at c11
  rw [hstate, hmessage, hfactory] at c10
  -- It runs in the block and the transaction of the call, and moves the value.
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ : msg.blockEnv = mid.message.blockEnv ∧
      msg.txEnv = mid.message.txEnv ∧ msg.shouldTransferValue = true ∧
      msg.disablePrecompiles = false ∧ msg.isCallCode = false ∧ msg.reservoir = 0 := by
    rcases createStep_create2_cases hstack created with ⟨_, _, h⟩ | ⟨_, h, -⟩ |
        ⟨_, _, _, h, -, -, -, e1, e2, e3, e4, e5, -, ⟨_, -, e6⟩, -⟩
    · cases h
    · cases h
    · cases h
      exact ⟨e1, e2, e3, e4, e5, e6⟩
  obtain ⟨ended, ran, ok, deposited⟩ := deposits msg caller.state (by rw [e1, hmessage])
    (by rw [e2, hmessage]) (by rw [m2, hmessage, hfactory]) m3 m4
    (by rw [m1]; unfold create2Price; omega) e6 m8 e3 (m6.trans (by rw [hmemory, initCode])) m7
    m5 (by rw [m9, hmessage]) m10 e4 e5 c10
  rw [← c11] at ran
  have lt : msg.gas < bound :=
    Nat.lt_of_lt_of_le (step_decreases fork hrunning sent).1
      (Nat.le_trans (reach.gasHeld_le Step.gasHeld_le) within)
  have ranChild : processRunner fork bound caller msg lt = .ok ended := by
    simp only [processRunner, m3]
    exact ran
  -- The factory resumes with the new address on top of its stack.
  obtain ⟨after, resumed, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
    resumeCreate_eq (child := ended.val) (address := create2Address FACTORY_ADDRESS
      (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size))
      (by rw [c5]; simp [STACK_LIMIT])
  rw [runFrame_of_step_eq_child hrunning sent lt ranChild resumed]
  -- From there the run returns the address, which the creation left in the state.
  have succeeded : ended.val.error.isNone = true := by rw [ok]; rfl
  have grown : caller.memory.size = ceil32 (message.calldata.size - 32) := by
    rw [c6, hmemory, size_memoryExtend, covered, size_memoryBeforeCreate hsize]
    rfl
  have held : ended.val.gas ≤ msg.gas := ended.property
  have start : evm.gas ≤ bound := within
  have hstart : evm.gas = gas := hat.2.2.2.2.2.2.1
  have resumedAt : At runtimeCode message 48 ((if ended.val.error.isNone then
      (create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size)).toU256 else 0) ::
      [0, initCodeSize message]) caller.memory after.gas after.state after.substate
      after.returnData after :=
    ⟨by rw [a1, c1, hcode], by rw [a2, c2, hjumps], by rw [a3, c3, hmessage],
      by rw [a4, c4, hpc], by rw [a5, c5], a6, rfl, by rw [a8, c8, hrunning],
      by rw [a9, c9, herror], by rw [ao, co, houtput], rfl, rfl, rfl⟩
  obtain ⟨stopped, ran', ends⟩ := Spec.runFrame (runChild := processRunner fork bound)
    (endsAt hbyz hlong grown (by rw [a7, c7]; unfold gasToReturn; omega)) resumedAt
    (show after.gas ≤ bound by rw [a7, c7]; omega)
  rw [ite_eq_left ⟨succeeded, hzero⟩] at ends
  obtain ⟨stoppedFlag, error, output, -, hstopped, -⟩ := ends
  refine ⟨stopped, ran', stoppedFlag, error, output, ?_⟩
  rw [hstopped, a10]
  simp only [incorporateChild, succeeded, ite_true]
  exact deposited

/-! ## The success path under the meter of EIP-8037

From Glamsterdam the frames carry the meter of EIP-8037, with a reservoir of state gas.

CREATE2 then pays the state gas of a new account, and passes the whole reservoir to the creation.

A failed creation refills that state gas, and the factory takes back the meter of the creation.
-/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A frame moved to a counter, with the meter `gas` and the named fields, runs the factory. -/
private theorem atG_of_asCounter {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {evm : Evm fork Meter} {g : Nat}
    (h : At runtimeCode message pc stack memory g state substate returnData (asCounter evm g) ∧
      evm.gas = gas) :
    AtG message pc stack memory gas state substate returnData evm := by
  obtain ⟨⟨code, jumps, sent, hpc, hstack, hmemory, -, running, error, output, hs, hss, hrd⟩,
    hg⟩ := h
  exact ⟨code, jumps, sent, hpc, hstack, hmemory, hg, running, error, output, hs, hss, hrd⟩

omit [LawfulGasMeter Meter] in
/-- CREATE2 at pc 47 under any meter sends the creation, and the factory resumes at pc 48. -/
private theorem create2Exact (hfork : .berlin ≤ fork)
    {message : Message fork}
    {gas paid staked sent : Meter} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {address : Address}
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·))
    -- The factory holds the value of the call.
    (hbal : message.value ≤ (state.getAccount message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- `address` is the CREATE2 address of the factory, the salt and the init code.
    (haddress : create2Address message.currentTarget (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) = address)
    -- It holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable address = true)
    -- The meter pays the price of CREATE2 in execution gas, which leaves `paid`.
    (hpaid : GasMeter.charge gas (create2Price fork message) = .ok paid)
    -- Then it pays the state gas of a new account at the address, which leaves `staked`.
    (hstaked : GasMeter.chargeState paid (createNewAccountStateGas fork state address) =
      .ok staked)
    -- Then it pays the gas of the message from its gas left, which leaves `sent`.
    (hsent : GasMeter.charge staked (createMessageGas fork (GasMeter.gasLeft staked)) = .ok sent)
    -- The factory has reached CREATE2 with the operands on its stack.
    {evm : Evm fork Meter}
    (hat : AtG message 47 [message.value, 0, initCodeSize message, loadWord message.calldata 0 32,
      0, initCodeSize message] (memoryBeforeCreate message) gas state substate returnData evm) :
    -- The step sends the creation before any assumption on its result.
    evm.running = true ∧ ∃ caller msg resume,
        step fork evm = .ok (.child caller msg resume) ∧
        -- The state of the factory has its nonce grown, after the reads of both accounts.
        ((state.recordAccountRead message.currentTarget).recordAccountRead address).incrementNonce
          fork message.currentTarget = .ok caller.state ∧
        -- The creation accesses the new address, by EIP-2929.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert address } ∧
        -- The factory keeps the meter after the charges, with no reservoir.
        caller.gas = GasMeter.drain sent ∧
        -- The message has the gas paid for it, and the reservoir of the factory.
        msg.gas = createMessageGas fork (GasMeter.gasLeft staked) ∧
        msg.reservoir = GasMeter.reservoir sent ∧
        -- It runs in the block and the transaction of the call.
        msg.blockEnv = message.blockEnv ∧ msg.txEnv = message.txEnv ∧
        -- It comes from the factory, has no target, and runs at the new address.
        msg.caller = message.currentTarget ∧ msg.target = none ∧ msg.currentTarget = address ∧
        -- It has no code address, and its code is the call data past the salt.
        msg.codeAddress = none ∧ msg.code = message.calldata.extract 32 message.calldata.size ∧
        -- It has no data, and carries and moves the value of the call.
        msg.calldata = .empty ∧ msg.value = message.value ∧ msg.shouldTransferValue = true ∧
        -- It is one frame deeper, and is not static.
        msg.depth = message.depth + 1 ∧ msg.isStatic = false ∧
        -- It runs the precompiles, and is no CALLCODE.
        msg.disablePrecompiles = false ∧ msg.isCallCode = false ∧
        -- The init code runs for the new account.
        msg.creating = true ∧
        -- Every outcome of the child resumes the factory.
        ∀ child, ∃ after, resume child = .ok after ∧
        -- The factory pushes the new address on success, and 0 otherwise.
        AtG message 48 ((if child.error.isNone then address.toU256 else 0) ::
            [0, initCodeSize message])
          (memoryExtend (memoryBeforeCreate message) (extendMemory
            (memoryBeforeCreate message).size [(0, initCodeSize message)]).expandBy)
          -- It takes back the meter of the creation.
          --
          -- A failure also refills the state gas of the new account.
          (if child.error.isNone then GasMeter.absorb caller.gas child.gas true
            else GasMeter.refill (GasMeter.absorb caller.gas child.gas false)
              (createNewAccountStateGas fork state address))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          (if child.error.isNone then .empty else child.output) after := by
  subst haddress
  have hn := toNat_initCodeSize hsize
  obtain ⟨-, initCode⟩ := grownMemory hlong hsize
  have free : (extendMemory (memoryBeforeCreate message).size
      [(0, initCodeSize message)]).cost = 0 := by
    rw [extendMemory_of_le]
    rw [size_memoryBeforeCreate hsize, hn]
    have := le_ceil32 (message.calldata.size - 32)
    have h0 : (0 : U256).toNat = 0 := rfl
    omega
  obtain ⟨hcode, hjumps, hmessage, hpc, hstack, hmemory, hgas, hrunning, herror, houtput,
    hstate, hsubstate, -⟩ := hat
  obtain ⟨caller, msg, created, c1, c2, c3, c4, c5, c6, c7, c8, c9, co, c10, c11, m1, mr, mb, mt,
      m2, m3, m4, m5, m6, m7, m8, ms, m9, m10, mp, mc⟩ :=
    createStep_sends hfork (scheme := .create2 (loadWord message.calldata 0 32))
      (value := message.value) (start := 0) (size := initCodeSize message)
      (rest := [0, initCodeSize message]) (address := create2Address message.currentTarget
        (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size))
      hstack (by rw [hmessage]; exact hstatic)
      (by rw [hn]; exact hinit) (by rw [hstate, hmessage]; exact hbal)
      (by rw [hstate, hmessage]; exact hnonce) (by rw [hmessage]; exact hdepth)
      (by rw [hmessage, hmemory, initCode]; rfl) (by rw [hstate]; exact hdeploy)
      (by
        rw [hgas, hmemory, free, Nat.add_zero]
        simp only [CreateScheme.kind, CreateKind.hashCost, hn]
        exact hpaid)
      (by rw [hstate]; exact hstaked) hsent
  refine ⟨hrunning, caller, msg, resumeCreate fork caller (createNewAccountStateGas fork evm.state
    (create2Address message.currentTarget (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size))) (create2Address message.currentTarget
      (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size)), ?_,
    ?_⟩
  · rw [step_of_messageInstruction (by rw [hcode, hpc]; decide)
      (by simp only [hcode, hpc]; exact ofByte_of_decode rfl (Nat.le_trans (by decide) hfork))
      instruction_create2 (messageInstruction_create2 (Nat.le_trans (by decide) hfork))
      (fun _ => rfl)]
    exact created
  have creating : msg.creating = true := by
    rcases createStep_create2_cases hstack created with ⟨_, _, h⟩ | ⟨_, h, -⟩ |
        ⟨_, _, _, h, -, -, -, -, -, -, -, -, hc, -⟩
    · cases h
    · cases h
    · cases h
      exact hc
  rw [hstate, hmessage] at c10
  refine ⟨c10, by rw [c11, hsubstate], c7, m1, mr, by rw [mb, hmessage], by rw [mt, hmessage],
    by rw [m2, hmessage], m3, m4, m5, by rw [m6, hmemory, initCode], m7, m8, ms,
    by rw [m9, hmessage], m10, mp, mc, creating, ?_⟩
  intro child
  obtain ⟨after, resumed, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
    resumeCreate_ok (child := child) (newAccount := createNewAccountStateGas fork evm.state
      (create2Address message.currentTarget (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size)))
      (address := create2Address message.currentTarget (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size))
      (by rw [c5]; simp [STACK_LIMIT])
  refine ⟨after, resumed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a10, a11, a12⟩
  · rw [a1, c1, hcode]
  · rw [a2, c2, hjumps]
  · rw [a3, c3, hmessage]
  · rw [a4, c4, hpc]
  · rw [a5, c5]
  · rw [a6, c6, hmemory]
  · rw [a7, hstate]
  · rw [a8, c8, hrunning]
  · rw [a9, c9, herror]
  · rw [ao, co, houtput]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Memory after CREATE2 covers the init code in whole words. -/
private theorem size_memoryAfterCreate {message : Message fork}
    (hsize : message.calldata.size < 2 ^ 256) :
    (memoryExtend (memoryBeforeCreate message) (extendMemory
      (memoryBeforeCreate message).size [(0, initCodeSize message)]).expandBy).size =
      ceil32 (message.calldata.size - 32) := by
  rw [size_memoryExtend, extendMemory_of_le, size_memoryBeforeCreate hsize]
  · rfl
  · rw [size_memoryBeforeCreate hsize, toNat_initCodeSize hsize]
    have := le_ceil32 (message.calldata.size - 32)
    have h0 : (0 : U256).toNat = 0 := rfl
    omega

/-- The meter of EIP-8037 keeps at least the gas left of the caller when a child ends. -/
private theorem gasLeft_le_absorb (caller child : StateGasMeter) (succeeded : Bool) :
    caller.gasLeft ≤ (GasMeter.absorb caller child succeeded).gasLeft := by
  simp only [GasMeter.absorb, StateGasMeter.absorb]
  cases succeeded
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte, StateGasMeter.repay]
    omega

/-- A refill of the meter of EIP-8037 keeps at least its gas left. -/
private theorem gasLeft_le_refill (meter : StateGasMeter) (amount : Nat) :
    meter.gasLeft ≤ (GasMeter.refill meter amount).gasLeft := by
  simp only [GasMeter.refill, StateGasMeter.refill]
  omega

/-- Under the meter of EIP-8037, from Berlin, the factory runs CREATE2, then returns or reverts.

Each meter of the run is exact: the state gas of the new account, and the reservoir passed on.

Glamsterdam runs this meter; before it, a creation pays no state gas. -/
theorem specUnder_create2_stateGas
    -- The fork is Berlin or later, as the rule of CREATE2 asks.
    (hfork : .berlin ≤ fork)
    -- The assumption on the frame that ends the creation, and the message of the factory.
    {callee : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    {message : Message fork}
    -- The meter at the start, and the meter once CREATE2 pays the state gas of the new account.
    {meter staked : StateGasMeter}
    -- The state, the substate and the return data of the frame.
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·))
    -- The factory holds the value of the call.
    (hbal : message.value ≤ (state.getAccount message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The CREATE2 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable (create2Address message.currentTarget
      (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size)) = true)
    -- The gas left covers the run to CREATE2 and its price in execution gas.
    (hgas : gasBeforeCreate2 message + create2Price fork message ≤ meter.gasLeft)
    -- Then the meter pays the state gas of a new account at the address, which leaves `staked`.
    (hstaked : GasMeter.chargeState
      { meter with
        gasLeft := meter.gasLeft - (gasBeforeCreate2 message + create2Price fork message) }
      (createNewAccountStateGas fork state (create2Address message.currentTarget
        (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size))) =
      .ok staked)
    -- The gas left then covers 64 times the run after CREATE2.
    (hreturn : 64 * gasToReturn message ≤ staked.gasLeft) :
    -- `address` is the CREATE2 address of the factory, the salt and the init code.
    let address := create2Address message.currentTarget (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size)
    -- `kept` is the meter that the factory keeps: one 64th of the gas left, and no reservoir.
    let kept : StateGasMeter := { staked with gasLeft := staked.gasLeft / 64, reservoir := 0 }
    -- Under the assumption, the frame of the factory at its start runs to a stopped frame.
    SpecUnder fork callee
      (fun evm => At runtimeCode message 0 [] .empty meter.gasLeft state substate returnData
        (asCounter evm meter.gasLeft) ∧ evm.gas = meter)
      -- Some frame `caller`, message `msg` and frame `child` that ends it meet the assumption.
      fun stopped => ∃ caller msg child, callee caller msg child ∧
        -- That frame holds at most the gas of the message.
        GasMeter.gasHeld child.gas ≤ msg.gas ∧
        -- The state of the factory has its nonce grown, after the reads of both accounts.
        ((state.recordAccountRead message.currentTarget).recordAccountRead address).incrementNonce
          fork message.currentTarget = .ok caller.state ∧
        -- The creation accesses the new address, by EIP-2929.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert address } ∧
        -- The factory keeps the meter `kept` while the creation runs.
        caller.gas = kept ∧
        -- The factory passes on all but one 64th of the gas left, by EIP-150.
        msg.gas = staked.gasLeft - staked.gasLeft / 64 ∧
        -- It passes on its whole reservoir, by EIP-8037.
        msg.reservoir = staked.reservoir ∧
        -- The message runs in the block and the transaction of the call.
        msg.blockEnv = message.blockEnv ∧ msg.txEnv = message.txEnv ∧
        -- The message comes from the factory.
        msg.caller = message.currentTarget ∧
        -- It has no target.
        msg.target = none ∧
        -- It runs at the new address.
        msg.currentTarget = address ∧
        -- It has no code address.
        msg.codeAddress = none ∧
        -- Its code is the call data past the salt.
        msg.code = message.calldata.extract 32 message.calldata.size ∧
        -- It has no data.
        msg.calldata = .empty ∧
        -- It carries the value of the call, and moves it.
        msg.value = message.value ∧ msg.shouldTransferValue = true ∧
        -- It is one frame deeper.
        msg.depth = message.depth + 1 ∧
        -- It is not static.
        msg.isStatic = false ∧
        -- It runs the precompiles, and is no CALLCODE.
        msg.disablePrecompiles = false ∧ msg.isCallCode = false ∧
        -- The factory takes back the meter of the creation.
        --
        -- A failed creation also refills the state gas of the new account, by EIP-8037.
        let resumed := if child.error.isNone then GasMeter.absorb kept child.gas true
          else GasMeter.refill (GasMeter.absorb kept child.gas false)
            (createNewAccountStateGas fork state address)
        -- When the creation succeeds at an address other than 0, the factory returns it.
        if child.error.isNone ∧ address.toU256 ≠ 0 then
          stopped.running = false ∧ stopped.error = none ∧
            stopped.output = { data := address.toArray } ∧
            -- It pays the run after CREATE2 from the gas left.
            stopped.gas = { resumed with gasLeft := resumed.gasLeft - gasToReturn message } ∧
            stopped.state = (incorporateChild fork caller child).state ∧
            stopped.substate = (incorporateChild fork caller child).substate
        -- Otherwise it reverts with no data.
        else
          stopped.running = false ∧ stopped.error = some .revert ∧ stopped.output = .empty ∧
            -- The meter is that of the frame at REVERT, before the message rolls back state gas.
            stopped.gas = { resumed with gasLeft := resumed.gasLeft - gasToRevert } ∧
            stopped.state = (incorporateChild fork caller child).state ∧
            stopped.substate = (incorporateChild fork caller child).substate := by
  intro address kept
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  -- The run to CREATE2 pays its prices from the gas left.
  have before := foldlM_charge_stateGas (pricesToCreate2 message) (meter := meter)
    (by rw [sum_pricesToCreate2 hsize]; omega)
  rw [sum_pricesToCreate2 hsize] at before
  -- CREATE2 pays its price, then the message gas, from the gas left.
  have hpaid : GasMeter.charge { meter with gasLeft := meter.gasLeft - gasBeforeCreate2 message }
      (create2Price fork message) = .ok { meter with
        gasLeft := meter.gasLeft - (gasBeforeCreate2 message + create2Price fork message) } := by
    simp only [GasMeter.charge, StateGasMeter.charge, Nat.sub_sub]
    rw [ite_eq_right (by omega)]
  have hsent : GasMeter.charge staked (createMessageGas fork (GasMeter.gasLeft staked)) =
      .ok { staked with gasLeft := staked.gasLeft / 64 } := by
    simp only [GasMeter.charge, StateGasMeter.charge, GasMeter.gasLeft,
      createMessageGas_of_tangerineWhistle htw]
    rw [ite_eq_right (by omega)]
    congr 2
    omega
  refine SpecUnder.seq (HoareUnder.of_hoare (Triple.seq
    (Triple.of_imp fun _ h => atG_of_asCounter h) (toCreate2Exact hlong hsize before))) ?_
  -- If the runner finishes the child, the factory resumes at pc 48.
  intro bound runChild meets mid atCreate within
  obtain ⟨running, caller, msg, resume, sent, hstate, hsub, hkept, hmg, hmr, hmb, hmt, hcaller,
    htarget, hcur, hcodeaddr, hcode, hdata, hvalue, hms, hdepth', hstatic', hmp, hmc, -, next⟩ :=
    create2Exact hfork hlong hsize hstatic hinit hbal hnonce hdepth rfl hdeploy hpaid hstaked
      hsent atCreate
  have lt := Nat.lt_of_lt_of_le (step_decreases fork running sent).1 within
  cases ran : runChild caller msg lt
  case error e => exact ⟨mid, .refl mid, .inr ⟨running, caller, msg, resume, sent, lt, e, ran⟩⟩
  rename_i child
  obtain ⟨evm, back, hat⟩ := next child.val
  have took : StepBy fork bound runChild mid evm := .child running sent lt ran back
  have hcallee := meets.ok caller msg lt child ran
  have held := child.property
  have hkept' : caller.gas = kept := hkept
  rw [hkept'] at hat
  have hgrown := size_memoryAfterCreate hsize
  -- The meter at pc 48 holds at least the gas left that the factory kept.
  let resumed := if child.val.error.isNone then GasMeter.absorb kept child.val.gas true
    else GasMeter.refill (GasMeter.absorb kept child.val.gas false)
      (createNewAccountStateGas fork state address)
  have enough : gasToReturn message ≤ resumed.gasLeft := by
    have keeps : kept.gasLeft ≤ resumed.gasLeft := by
      by_cases ok : child.val.error.isNone = true
      · simp only [resumed, ok, ↓reduceIte]
        exact gasLeft_le_absorb _ _ _
      · simp only [resumed, ok, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans (gasLeft_le_absorb _ _ _) (gasLeft_le_refill _ _)
    have : gasToReturn message ≤ staked.gasLeft / 64 := by omega
    exact Nat.le_trans this keeps
  have returned := foldlM_charge_stateGas
    (pricesToReturn (if message.calldata.size = 32 then 3 else 0)) (meter := resumed)
    (by rw [sum_pricesToReturn]; exact enough)
  rw [sum_pricesToReturn] at returned
  have reverted := foldlM_charge_stateGas pricesToRevert (meter := resumed) (by
    rw [sum_pricesToRevert]
    unfold gasToReturn at enough
    unfold gasToRevert
    omega)
  rw [sum_pricesToRevert] at reverted
  obtain ⟨stopped, reaches, halted, ended⟩ :=
    endsExact hbyz hlong hgrown returned reverted evm hat
  refine ⟨stopped, (Reaches.single took).trans (reaches.mono fun h => .step h), .inl ⟨halted,
    caller, msg, child.val, hcallee, held, hstate, hsub, hkept', ?_, hmr.trans rfl, hmb, hmt,
    hcaller, htarget, hcur, hcodeaddr, hcode, hdata, hvalue, hms, hdepth', hstatic', hmp, hmc,
    ended⟩⟩
  rw [hmg, createMessageGas_of_tangerineWhistle htw]
  rfl

/-- Under the meter of EIP-8037, from Berlin, a factory call whose creation deposits code returns.

Its meter at the end is exact, from the meter `childEnd` that the creation ends with.

Glamsterdam runs this meter; before it, a creation pays no state gas. -/
theorem runFrame_deploys_stateGas
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The message of the call, the fields of its frame, and the code that the creation deposits.
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {returnData code : ByteArray} {address : Address}
    -- The meter at the start, once CREATE2 pays the state gas of the account, and of the creation.
    {meter staked childEnd : StateGasMeter}
    -- The frame runs at the address of the factory; its code in the state is out of scope.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- The call data holds the 32 bytes of the salt, and its size fits a word.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·))
    -- The factory holds the value of the call.
    (hbal : message.value ≤ (state.getAccount FACTORY_ADDRESS).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- `address` is the CREATE2 address of the factory, the salt and the init code.
    (haddress : create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) = address)
    -- It holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable address = true)
    -- Its word is not 0: on a word of 0, the factory reverts even after a successful creation.
    (hzero : address.toU256 ≠ 0)
    -- The gas left covers the run to CREATE2 and its price in execution gas.
    (hgas : gasBeforeCreate2 message + create2Price fork message ≤ meter.gasLeft)
    -- Then the meter pays the state gas of a new account at the address, which leaves `staked`.
    (hstaked : GasMeter.chargeState
      { meter with
        gasLeft := meter.gasLeft - (gasBeforeCreate2 message + create2Price fork message) }
      (createNewAccountStateGas fork state address) = .ok staked)
    -- The gas left then covers 64 times the run after CREATE2.
    (hreturn : 64 * gasToReturn message ≤ staked.gasLeft)
    -- The creation that CREATE2 sends deposits `code`: each field of its message is fixed below.
    (deposits : ∀ (msg : Message fork) (created : TransactionState),
      -- The message runs in the block of the call.
      msg.blockEnv = message.blockEnv →
      -- It runs in the transaction of the call.
      msg.txEnv = message.txEnv →
      -- It comes from the factory.
      msg.caller = FACTORY_ADDRESS →
      -- It has no target.
      msg.target = none →
      -- It runs at the CREATE2 address.
      msg.currentTarget = address →
      -- It has all but one 64th of the gas left once CREATE2 is paid, by EIP-150.
      msg.gas = staked.gasLeft - staked.gasLeft / 64 →
      -- It has the whole reservoir of the factory, by EIP-8037.
      msg.reservoir = staked.reservoir →
      -- It carries the value of the call.
      msg.value = message.value →
      -- It moves that value.
      msg.shouldTransferValue = true →
      -- Its code is the call data past the salt.
      msg.code = message.calldata.extract 32 message.calldata.size →
      -- It has no data.
      msg.calldata = .empty →
      -- It has no code address.
      msg.codeAddress = none →
      -- It is one frame deeper.
      msg.depth = message.depth + 1 →
      -- It is not static.
      msg.isStatic = false →
      -- It runs the precompiles.
      msg.disablePrecompiles = false →
      -- It is no CALLCODE.
      msg.isCallCode = false →
      -- It starts from the state of the factory with its nonce grown, after the reads.
      ((state.recordAccountRead FACTORY_ADDRESS).recordAccountRead address).incrementNonce fork
        FACTORY_ADDRESS = .ok created →
      -- The creation then ends with no error and the meter `childEnd`.
      ∃ ended, processCreateMessage (Meter := StateGasMeter) fork msg created
          ({ substate with accessedAddresses := substate.accessedAddresses.insert address } :
            Substate).child = .ok ended ∧
        ended.val.error = none ∧ ended.val.gas = childEnd ∧
        -- The new account holds `code`.
        ended.val.state.getAccountCode address = .ok code)
    -- The bound on the gas of messages, and a frame of the factory.
    {bound : Nat} {evm : Evm fork StateGasMeter}
    -- The frame is at the start of the factory, with the fields above.
    (hat : At runtimeCode message 0 [] .empty meter.gasLeft state substate returnData
      (asCounter evm meter.gasLeft))
    -- Its meter is `meter`.
    (hmeter : evm.gas = meter)
    -- Its gas is within the bound.
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- `resumed` is the meter of the factory once it takes back the meter of the creation.
    --
    -- While the creation runs, the factory keeps one 64th of its gas left and no reservoir.
    let resumed := GasMeter.absorb
      ({ staked with gasLeft := staked.gasLeft / 64, reservoir := 0 } : StateGasMeter) childEnd true
    -- The run of the frame, with the runner of the interpreter, stops with a frame `stopped`.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      -- It has stopped.
      stopped.running = false ∧
      -- It has no error.
      stopped.error = none ∧
      -- It returns the 20 bytes of the CREATE2 address.
      stopped.output = { data := address.toArray } ∧
      -- Its meter is `resumed`, less the run after CREATE2 from the gas left.
      stopped.gas = { resumed with gasLeft := resumed.gasLeft - gasToReturn message } ∧
      -- The account at that address holds `code`.
      stopped.state.getAccountCode address = .ok code := by
  intro resumed
  subst haddress
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hn := toNat_initCodeSize hsize
  obtain ⟨-, initCode⟩ := grownMemory hlong hsize
  have covered : extendMemory (memoryBeforeCreate message).size [(0, initCodeSize message)] =
      { cost := 0, expandBy := 0 } :=
    extendMemory_of_le (by
      rw [size_memoryBeforeCreate hsize, hn]
      have := le_ceil32 (message.calldata.size - 32)
      have h0 : (0 : U256).toNat = 0 := rfl
      omega)
  have free : (extendMemory (memoryBeforeCreate message).size
      [(0, initCodeSize message)]).cost = 0 := by rw [covered]
  -- The run reaches CREATE2 at pc 47, once it pays its prices from the gas left.
  have before := foldlM_charge_stateGas (pricesToCreate2 message) (meter := meter)
    (by rw [sum_pricesToCreate2 hsize]; omega)
  rw [sum_pricesToCreate2 hsize] at before
  obtain ⟨mid, reach, hcode, hjumps, hmessage, hpc, hstack, hmemory, hgasMid, hrunning, herror,
      houtput, hstate, hsubstate, -⟩ :=
    toCreate2Exact hlong hsize before evm (atG_of_asCounter ⟨hat, hmeter⟩)
  rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq reach within]
  -- CREATE2 pays its price, the state gas of the account, then the gas of the creation.
  have hpaid : GasMeter.charge { meter with gasLeft := meter.gasLeft - gasBeforeCreate2 message }
      (create2Price fork message) = .ok { meter with
        gasLeft := meter.gasLeft - (gasBeforeCreate2 message + create2Price fork message) } := by
    simp only [GasMeter.charge, StateGasMeter.charge, Nat.sub_sub]
    rw [ite_eq_right (by omega)]
  have hsent : GasMeter.charge staked (createMessageGas fork (GasMeter.gasLeft staked)) =
      .ok { staked with gasLeft := staked.gasLeft / 64 } := by
    simp only [GasMeter.charge, StateGasMeter.charge, GasMeter.gasLeft,
      createMessageGas_of_tangerineWhistle htw]
    rw [ite_eq_right (by omega)]
    congr 2
    omega
  obtain ⟨caller, msg, created, c1, c2, c3, c4, c5, c6, c7, c8, c9, co, c10, c11, m1, mr, mb, mt,
      m2, m3, m4, m5, m6, m7, m8, ms, m9, m10, mp, mc⟩ :=
    createStep_sends hfork (scheme := .create2 (loadWord message.calldata 0 32))
      (value := message.value) (start := 0) (size := initCodeSize message)
      (rest := [0, initCodeSize message]) (address := create2Address FACTORY_ADDRESS
        (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size))
      hstack (by rw [hmessage]; exact hstatic) (by rw [hn]; exact hinit)
      (by rw [hstate, hmessage, hfactory]; exact hbal)
      (by rw [hstate, hmessage, hfactory]; exact hnonce) (by rw [hmessage]; exact hdepth)
      (by rw [hmessage, hmemory, initCode, hfactory]; rfl) (by rw [hstate]; exact hdeploy)
      (by
        rw [hgasMid, hmemory, free, Nat.add_zero]
        simp only [CreateScheme.kind, CreateKind.hashCost, hn]
        exact hpaid)
      (by rw [hstate]; exact hstaked) hsent
  have sent : step fork mid = .ok (.child caller msg (resumeCreate fork caller
      (createNewAccountStateGas fork mid.state (create2Address FACTORY_ADDRESS
        (loadWord message.calldata 0 32) (message.calldata.extract 32 message.calldata.size)))
      (create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size)))) := by
    rw [step_of_messageInstruction (by rw [hcode, hpc]; decide)
      (by simp only [hcode, hpc]; exact ofByte_of_decode rfl (Nat.le_trans (by decide) hfork))
      instruction_create2 (messageInstruction_create2 (Nat.le_trans (by decide) hfork))
      (fun _ => rfl)]
    exact created
  -- The creation deposits `code`, by the hypothesis on its message.
  rw [hstate, hmessage, hfactory] at c10
  rw [hsubstate] at c11
  obtain ⟨ended, ran, ok, hend, deposited⟩ := deposits msg caller.state (by rw [mb, hmessage])
    (by rw [mt, hmessage]) (by rw [m2, hmessage, hfactory]) m3 m4
    (by rw [m1, createMessageGas_of_tangerineWhistle htw]; rfl) (by rw [mr]; rfl) m8 ms
    (by rw [m6, hmemory, initCode]) m7 m5 (by rw [m9, hmessage]) m10 mp mc c10
  rw [← c11] at ran
  have lt : msg.gas < bound :=
    Nat.lt_of_lt_of_le (step_decreases fork hrunning sent).1
      (Nat.le_trans (reach.gasHeld_le Step.gasHeld_le) within)
  have ranChild : processRunner fork bound caller msg lt = .ok ended := by
    simp only [processRunner, m3]
    exact ran
  -- The factory resumes with the new address on top of its stack.
  obtain ⟨after, resumedAfter, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
    resumeCreate_ok (child := ended.val) (newAccount := createNewAccountStateGas fork mid.state
      (create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size)))
      (address := create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size))
      (by rw [c5]; simp [STACK_LIMIT])
  rw [runFrame_of_step_eq_child hrunning sent lt ranChild resumedAfter]
  have succeeded : ended.val.error.isNone = true := by rw [ok]; rfl
  -- The factory takes back the meter of the creation, which succeeded.
  have hafter : after.gas = resumed := by
    rw [a7, ite_eq_left succeeded, c7, hend]
    rfl
  -- That meter holds the gas left that the factory kept, which pays the run after CREATE2.
  have enough : gasToReturn message ≤ resumed.gasLeft := by
    have keeps := gasLeft_le_absorb
      ({ staked with gasLeft := staked.gasLeft / 64, reservoir := 0 } : StateGasMeter)
      childEnd true
    have : gasToReturn message ≤ staked.gasLeft / 64 := by omega
    exact Nat.le_trans this keeps
  have returned := foldlM_charge_stateGas
    (pricesToReturn (if message.calldata.size = 32 then 3 else 0)) (meter := resumed)
    (by rw [sum_pricesToReturn]; exact enough)
  rw [sum_pricesToReturn] at returned
  have reverted := foldlM_charge_stateGas pricesToRevert (meter := resumed) (by
    rw [sum_pricesToRevert]
    unfold gasToReturn at enough
    unfold gasToRevert
    omega)
  rw [sum_pricesToRevert] at reverted
  -- Memory after CREATE2 covers the init code in whole words.
  have grown : caller.memory.size = ceil32 (message.calldata.size - 32) := by
    rw [c6, hmemory, size_memoryExtend, covered, size_memoryBeforeCreate hsize]
    rfl
  have resumedAt : AtG message 48 ((if ended.val.error.isNone then
      (create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
        (message.calldata.extract 32 message.calldata.size)).toU256 else 0) ::
      [0, initCodeSize message]) caller.memory resumed after.state after.substate
      after.returnData after :=
    ⟨by rw [a1, c1, hcode], by rw [a2, c2, hjumps], by rw [a3, c3, hmessage],
      by rw [a4, c4, hpc], by rw [a5, c5], a6, hafter, by rw [a8, c8, hrunning],
      by rw [a9, c9, herror], by rw [ao, co, houtput], rfl, rfl, rfl⟩
  -- From there the run returns the address, which the creation left in the state.
  obtain ⟨stopped, ran', ends⟩ := Spec.runFrame (runChild := processRunner fork bound)
    (endsExact hbyz hlong grown returned reverted) resumedAt
    (Nat.le_trans (gasHeld_le_of_measure_lt
      ((step_decreases fork hrunning sent).2 ended.1 after ended.2 resumedAfter))
      (Nat.le_trans (reach.gasHeld_le Step.gasHeld_le) within))
  rw [ite_eq_left ⟨succeeded, hzero⟩] at ends
  obtain ⟨stoppedFlag, error, output, hg, hstopped, -⟩ := ends
  refine ⟨stopped, ran', stoppedFlag, error, output, hg, ?_⟩
  rw [hstopped, a10]
  simp only [incorporateChild, succeeded, ite_true]
  exact deposited

/-! ## Calls from frame transactions

The [factory][eip-7997] keeps one 64th of the execution gas after it pays for CREATE2.

At a prefunded address the child can spend the whole [state gas pool][eip-8141] of the frame.

[eip-7997]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7997.md#specification
[eip-8141]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#frame-gas-pools
-/

/-- A frame call to the factory returns the new address and keeps the child's writes, or reverts. -/
theorem processMessage_frameGas
    -- The fork supports frame transactions.
    (hfork : .hegota ≤ fork)
    -- The factory call, its initial state and meter, and the address it creates.
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {meter : FrameGasMeter} {address : Address}
    -- The creation's success flag and the property it establishes on success.
    {ok : Bool} {post : TransactionState → FrameTxState →
      Std.ExtTreeMap Address (Std.ExtTreeSet EthLib.Base.Bytes32) → Prop}
    -- The message runs the factory code at the factory address.
    (hfactory : message.currentTarget = FACTORY_ADDRESS) (hcode : message.code = runtimeCode)
    -- The frame sends no value.
    (hvalue : message.value = 0)
    -- The call is not static and leaves room for a creation frame.
    (hstatic : message.isStatic = false) (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The code address is not a protocol verifier.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- No precompile runs instead of the factory code.
    (noPrecompile : precompileAddress fork message = none)
    -- The call data holds the 32-byte salt and fits a word in length.
    (hlong : 32 ≤ message.calldata.size) (hsize : message.calldata.size < 2 ^ 256)
    -- The init code fits the fork's size bound.
    (hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·))
    -- The factory's nonce can grow.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ MAX_NONCE)
    -- The address follows from the salt and the init code.
    (haddress : create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) = address)
    -- It is deployable and nonzero.
    (hdeploy : state.accountDeployable address = true) (hzero : address.toU256 ≠ 0)
    -- The account already exists, so the child gets the whole state gas pool.
    (hexists : createNewAccountStateGas fork state address = 0)
    -- The factory pays for CREATE2 and keeps enough gas to return or revert.
    (hgas : gasBeforeCreate2 message + create2Price fork message + 64 * gasToReturn message ≤
      meter.gasLeft)
    -- The meter fits the message.
    (held : GasMeter.gasHeld meter ≤ message.gas)
    -- The child runs the init code at the new address, without a value transfer.
    (creation : ∀ (msg : Message fork) (created : TransactionState),
      msg.currentTarget = address →
      msg.code = message.calldata.extract 32 message.calldata.size →
      msg.value = 0 → msg.codeAddress = none → msg.isStatic = false → msg.creating = true →
      -- The transaction environment is inherited.
      msg.txEnv = message.txEnv →
      -- The child gets all but one 64th of the remaining execution gas and the full pool.
      msg.gas = createMessageGas fork
        (meter.gasLeft - (gasBeforeCreate2 message + create2Price fork message)) →
      msg.reservoir = meter.pool →
      -- The factory has read both accounts and incremented its nonce.
      ((state.recordAccountRead FACTORY_ADDRESS).recordAccountRead address).incrementNonce fork
        FACTORY_ADDRESS = .ok created →
      -- The creation finishes with the stated success flag.
      ∃ ended, processCreateMessage (Meter := FrameGasMeter) fork msg created
          ({ substate with accessedAddresses := substate.accessedAddresses.insert address } :
            Substate).child = .ok ended ∧
        ended.val.error.isNone = ok ∧
        -- On success the property holds of the writes, frame context and warm slots.
        (ok = true → post ended.val.state ended.val.substate.frame
          ended.val.substate.accessedStorageKeys)) :
    -- The message runs to completion.
    ∃ result, processMessage fork message state substate meter held = .ok result ∧
      -- On success the factory returns the address.
      if ok then result.val.error = none ∧ result.val.output = { data := address.toArray } ∧
        -- The address stays warm and the child's property holds.
        address ∈ result.val.substate.accessedAddresses ∧
        post result.val.state result.val.substate.frame result.val.substate.accessedStorageKeys
      -- On failure it reverts with empty output.
      else result.val.error = some .revert ∧ result.val.output = .empty := by
  have berlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  -- The message enters the factory at pc 0 without moving value.
  have start : AtG message 0 [] .empty meter state substate .empty
      (startFrame message (startState fork message state) substate meter) := by
    have paris : ¬ fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
    rw [startState, ite_eq_right paris]
    exact ⟨hcode, congrArg validJumpDestinations hcode, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  have before := foldlM_charge_frameGas (pricesToCreate2 message) (meter := meter)
    (by rw [sum_pricesToCreate2 hsize]; omega)
  rw [sum_pricesToCreate2 hsize] at before
  obtain ⟨mid, reach, atCreate⟩ := toCreate2Exact hlong hsize before _ start
  -- CREATE2 pays its execution gas and passes the whole state gas pool to the child.
  let paid := { meter with
    gasLeft := meter.gasLeft - (gasBeforeCreate2 message + create2Price fork message) }
  have hpaid : GasMeter.charge { meter with gasLeft := meter.gasLeft - gasBeforeCreate2 message }
      (create2Price fork message) = .ok paid := by
    simp only [GasMeter.charge, paid, Nat.sub_sub]
    rw [ite_eq_right (by omega)]
  have staked : GasMeter.chargeState paid (createNewAccountStateGas fork state address) =
      .ok paid := by simp [hexists, GasMeter.chargeState, FrameGasMeter.chargeState]
  have sentGas : GasMeter.charge paid (createMessageGas fork (GasMeter.gasLeft paid)) =
      .ok { paid with gasLeft := paid.gasLeft / 64 } := by
    simp only [GasMeter.charge, GasMeter.gasLeft, createMessageGas_of_tangerineWhistle htw]
    rw [ite_eq_right (by omega)]
    congr 2
    omega
  obtain ⟨running, caller, msg, resume, sent, hstate, hsub, hkept, hmg, hmr, -, hmt, -,
      htarget, hcur, hcodeaddr, hinitcode, -, hmsgValue, -, -, hnonstatic, -, -, creating, next⟩ :=
    create2Exact berlin hlong hsize hstatic hinit (by simp [hvalue, BitVec.le_def])
      (by rw [hfactory]; exact hnonce) hdepth (by rw [hfactory]; exact haddress) hdeploy hpaid
      staked sentGas atCreate
  -- The child runs from the state after both account reads and the nonce increment.
  rw [hfactory] at hstate
  obtain ⟨child, ran, resultOk, hpost⟩ := creation msg caller.state hcur hinitcode
    (hmsgValue.trans hvalue) hcodeaddr hnonstatic creating hmt hmg hmr hstate
  -- The creation keeps the access to its address that CREATE2 recorded.
  have warm : address ∈ child.val.substate.accessedAddresses :=
    (accessesLe_processCreateMessage ran).addresses address Std.ExtTreeSet.mem_insert_self
  rw [← hsub] at ran
  have within : GasMeter.gasHeld mid.gas ≤ message.gas :=
    Nat.le_trans (reach.gasHeld_le Step.gasHeld_le) held
  have lt := Nat.lt_of_lt_of_le (step_decreases fork running sent).1 within
  have ranChild : processRunner fork message.gas caller msg lt = .ok child := by
    simp only [processRunner, htarget]
    exact ran
  obtain ⟨after, back, hat⟩ := next child.val
  -- Even when the child exhausts its gas, the factory can finish on the gas it kept.
  let resumed := if child.val.error.isNone then GasMeter.absorb caller.gas child.val.gas true
    else GasMeter.refill (GasMeter.absorb caller.gas child.val.gas false)
      (createNewAccountStateGas fork state address)
  have enough : gasToReturn message ≤ resumed.gasLeft := by
    have keeps : resumed.gasLeft = paid.gasLeft / 64 + child.val.gas.gasLeft := by
      unfold resumed
      rw [hkept]
      split <;> rfl
    rw [keeps]
    simp only [paid]
    omega
  have returned := foldlM_charge_frameGas
    (pricesToReturn (if message.calldata.size = 32 then 3 else 0)) (meter := resumed)
    (by rw [sum_pricesToReturn]; exact enough)
  rw [sum_pricesToReturn] at returned
  have reverted := foldlM_charge_frameGas pricesToRevert (meter := resumed) (by
    rw [sum_pricesToRevert]
    unfold gasToReturn at enough
    unfold gasToRevert
    omega)
  rw [sum_pricesToRevert] at reverted
  obtain ⟨stopped, tailRun, ends⟩ := Spec.runFrame (runChild := processRunner fork message.gas)
    (endsExact hbyz hlong (size_memoryAfterCreate hsize) returned reverted) hat
    (Nat.le_trans (gasHeld_le_of_measure_lt
      ((step_decreases fork running sent).2 child.1 after child.2 back)) within)
  -- Join the steps on both sides of CREATE2 on the interpreter's runner.
  have full : runFrame (step fork) (step_decreases fork) message.gas
      (processRunner fork message.gas) (startFrame message (startState fork message state)
        substate meter) held = .ok stopped := by
    rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq reach held,
      runFrame_of_step_eq_child running sent lt ranChild back]
    exact tailRun
  have mapped : Subtype.val <$> processMessage fork message state substate meter held =
      .ok (rollbackOnError state stopped) :=
    processMessage_map_val (by simp [hvalue]) plain noPrecompile full
  obtain ⟨result, ranResult, value⟩ := Base.map_ok_iff.mp mapped
  refine ⟨result, ranResult, ?_⟩
  rw [value]
  cases ok
  · rw [ite_eq_right (by simp [resultOk])] at ends
    obtain ⟨-, err, output, -⟩ := ends
    simp [rollbackOnError, err, output]
  · rw [ite_eq_left ⟨resultOk, hzero⟩] at ends
    obtain ⟨-, err, output, -, hs, hss⟩ := ends
    simp [rollbackOnError, err, output, hs, hss, incorporateChild, resultOk]
    exact ⟨warm, hpost rfl⟩

end EthLib.Execution.Evm.DeterministicFactory
