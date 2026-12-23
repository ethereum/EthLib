module

public import EthLib.Execution.Proofs.Evm.Logic.Reach
import EthLib.Base.Proofs.Address
import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
import EthLib.Execution.Proofs.Evm.Instructions.Return
import EthLib.Execution.Proofs.Evm.Logic.Copy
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

From Berlin to before Glamsterdam, the success path also has its exact gas and the deposited code.

Source: [EIP-7997, Specification][eip-7997].

[eip-7997]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7997.md#specification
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
      refine .inr (.inr ⟨_, _, _, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ⟨_, rfl, rfl⟩,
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
        ⟨caller, sent, resume, rfl, -, -, -, -, -, -, -, -, -, resumed⟩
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
        ⟨caller, message, resume, rfl, hvalue, hinit, htarget, -, -, -, -, -, -, resumed⟩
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

/-- The price of the CREATE2 of the factory before Glamsterdam: memory already covers the code. -/
def create2Price (fork : Fork) (message : Message fork) : Nat :=
  -- 32000, the base price of a creation.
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
  have hcopy := cost_extendMemory_initCode hsize
  have hn := toNat_initCodeSize hsize
  have hadd : OPCODE_ADD = 3 := rfl
  have hwords :
      wordCount (initCodeSize message).toNat = wordCount (message.calldata.size - 32) := by
    rw [hn]
  have hcopy' : (extendMemory ByteArray.empty.size [(0, initCodeSize message)]).cost =
      memoryGasCost (message.calldata.size - 32) := hcopy
  unfold gasBeforeCreate2 at hgas ⊢
  -- PUSH32 `2^256 - 32`, CALLDATASIZE and ADD leave the size of the init code.
  refine Triple.seq (Logic.push (n := 32) (word := BitVec.ofNat 256 (2 ^ 256 - 32)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (Logic.calldatasize (by decide) (by decide) (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (Logic.binary (byte := 0x01) (by decide) (by decide)
    (ofByte_of_decode (op := .add) rfl (Nat.zero_le _)) instruction_add (fun _ => rfl)
    (by omega)) ?_
  rw [add_eq_initCodeSize hlong hsize]
  -- PUSH1 0, DUP2, PUSH1 32, DUP3 and CALLDATACOPY copy the init code to offset 0.
  refine Triple.seq (Logic.push (n := 1) (word := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (Logic.dup 1 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (Logic.push (n := 1) (word := 32) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (Logic.dup 2 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  have memory : memoryWrite (memoryExtend .empty
      (extendMemory ByteArray.empty.size [(0, initCodeSize message)]).expandBy) (0 : U256).toNat
      ⟨(bufferRead message.calldata (32 : U256).toNat (initCodeSize message).toNat).toArray⟩ =
      memoryBeforeCreate message := by
    rw [← bufferBytes_eq, hn]
    rfl
  refine Triple.seq (Hoare.memory_eq (Logic.calldatacopy (by decide) (by decide)
    (by rw [hn, show ByteArray.empty.size = 0 from rfl, hcopy]; omega)) memory) ?_
  -- DUP1 and CALLDATALOAD read the salt, then DUP3, DUP3 and CALLVALUE end the operands.
  refine Triple.seq (Logic.dup 0 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (Logic.calldataload (by decide) (by decide) (by omega)) ?_
  refine Triple.seq (Logic.dup 2 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (Logic.dup 2 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  exact Hoare.gas_eq (Logic.callvalue (by decide) (by decide) (by omega)
    (by simp [STACK_LIMIT])) (by omega)

/-- From pc 48 under one counter, with an address other than 0 on top: return its 20 bytes. -/
private theorem returnsAt {message : Message fork} {size : U256} {memory : ByteArray} {gas : Nat}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray} {address : Address}
    -- The word of the address is not 0, and memory holds whole words.
    (nonzero : address.toU256 ≠ 0) (aligned : memory.size % 32 = 0)
    -- The frame holds the gas of the run, with the growth of memory for the word.
    (hgas : 44 + (extendMemory memory.size [(0, 32)]).cost ≤ gas) :
    -- The run returns the 20 bytes of the address, and pays the gas of the run.
    Spec fork (At runtimeCode message 48 [address.toU256, 0, size] memory gas state substate
        returnData)
      (Halted false { data := address.toArray }
        (gas - (44 + (extendMemory memory.size [(0, 32)]).cost)) state substate) := by
  have hiz : OPCODE_ISZERO = 3 := rfl
  have twice : isZero (isZero address.toU256) ≠ 0 := fun h => nonzero ((isZero_isZero _).mp h)
  -- DUP1, ISZERO, ISZERO, PUSH1 57 and JUMPI jump to 57 on a word other than 0.
  refine Spec.seq (Logic.dup 0 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.unary (byte := 0x15) (by decide) (by decide)
    (ofByte_of_decode (op := .iszero) rfl (Nat.zero_le _)) instruction_iszero (fun _ => rfl)
    (by omega)) ?_
  refine Spec.seq (Logic.unary (byte := 0x15) (by decide) (by decide)
    (ofByte_of_decode (op := .iszero) rfl (Nat.zero_le _)) instruction_iszero (fun _ => rfl)
    (by omega)) ?_
  refine Spec.seq (Logic.push (n := 1) (word := 57) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.jumpi_taken (by decide) (by decide) (by omega) twice (by decide)) ?_
  -- JUMPDEST, DUP1, DUP3 and MSTORE store the word of the address at 0.
  refine Spec.seq (Logic.jumpdest (by decide) (by decide) (by omega)) ?_
  refine Spec.seq (Logic.dup 0 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.dup 2 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.mstore (by decide) (by decide) (by omega)) ?_
  -- POP three times, PUSH1 20, PUSH1 12 and RETURN return the 20 low bytes of the word.
  refine Spec.seq (Logic.pop (by decide) (by decide) (by omega)) ?_
  refine Spec.seq (Logic.pop (by decide) (by decide) (by omega)) ?_
  refine Spec.seq (Logic.pop (by decide) (by decide) (by omega)) ?_
  refine Spec.seq (Logic.push (n := 1) (word := 20) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.push (n := 1) (word := 12) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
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
  refine Spec.consequence (Logic.«return» (by decide) (by decide) (by omega)) (fun _ h => h) ?_
  rintro evm ⟨stopped, error, output, hg, hs, hss⟩
  refine ⟨stopped, error, output.trans (returned_address aligned), ?_, hs, hss⟩
  rw [hg]
  omega

/-- From pc 48 under one counter, with 0 on top: revert with no data. -/
private theorem revertsAt (hfork : .byzantium ≤ fork) {message : Message fork} {size : U256}
    {memory : ByteArray} {gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} (hgas : gasToRevert ≤ gas) :
    Spec fork (At runtimeCode message 48 [0, 0, size] memory gas state substate returnData)
      (Halted true .empty (gas - gasToRevert) state substate) := by
  have hiz : OPCODE_ISZERO = 3 := rfl
  unfold gasToRevert at hgas ⊢
  -- DUP1, ISZERO, ISZERO, PUSH1 57 and JUMPI go on to the next opcode on 0.
  refine Spec.seq (Logic.dup 0 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.unary (byte := 0x15) (by decide) (by decide)
    (ofByte_of_decode (op := .iszero) rfl (Nat.zero_le _)) instruction_iszero (fun _ => rfl)
    (by omega)) ?_
  refine Spec.seq (Logic.unary (byte := 0x15) (by decide) (by decide)
    (ofByte_of_decode (op := .iszero) rfl (Nat.zero_le _)) instruction_iszero (fun _ => rfl)
    (by omega)) ?_
  refine Spec.seq (Logic.push (n := 1) (word := 57) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.jumpi_of_eq_zero (by decide) (by decide) (by omega) (by decide)) ?_
  -- DUP2, DUP3 and REVERT revert with the 0 bytes from 0.
  refine Spec.seq (Logic.dup 1 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (Logic.dup 2 (by decide) (by decide) rfl (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine Spec.consequence (Logic.revert hfork (by decide) (by decide)
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨stopped, error, output, hg, hs, hss⟩
  refine ⟨stopped, error, ?_, ?_, hs, hss⟩
  · rw [output]
    unfold memoryReadBytes
    exact ite_eq_left (by decide)
  · have free : (extendMemory memory.size [(0, 0)]).cost = 0 := by
      rw [extendMemory_of_length_eq_zero]
    rw [hg]
    omega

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
  unfold gasToReturn at hgas
  by_cases ok : succeeded = true ∧ address.toU256 ≠ 0
  · -- On success at an address other than 0, the factory returns it.
    rw [ite_eq_left ok.1]
    refine Spec.consequence (returnsAt ok.2 aligned (by rw [hstore]; omega)) (fun _ h => h) ?_
    rintro stopped ⟨stopped', error, output, hg, hs, hss⟩
    rw [ite_eq_left ok]
    refine ⟨stopped', error, output, ?_, hs, hss⟩
    rw [hg, hstore]
    unfold gasToReturn
    omega
  · -- Otherwise the word is 0, and the factory reverts.
    have zero : (if succeeded then address.toU256 else 0) = 0 := by
      by_cases hs : succeeded = true
      · rw [ite_eq_left hs]
        exact Classical.not_not.mp fun h => ok ⟨hs, h⟩
      · rw [ite_eq_right hs]
    rw [zero]
    refine Spec.consequence (revertsAt hbyz (by unfold gasToRevert; omega)) (fun _ h => h) ?_
    intro stopped h
    rw [ite_eq_right ok]
    exact h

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
        ⟨_, _, _, h, -, -, -, e1, e2, e3, e4, e5, ⟨_, -, e6⟩, -⟩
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

end EthLib.Execution.Evm.DeterministicFactory
