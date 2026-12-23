module

public import EthLib.Execution.Proofs.Evm.Logic.Reach
import EthLib.Base.Proofs.Address
import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
import EthLib.Execution.Proofs.Evm.Instructions.Return
import EthLib.Execution.Proofs.Evm.Logic.Copy
import EthLib.Execution.Proofs.Evm.Logic.Create
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Logic.Rules
import EthLib.Execution.Proofs.Evm.Padding.Basic

/-!
# Proofs: the deterministic CREATE2 factory of EIP-7997

On call data of at least 32 bytes, the factory creates with the first 32 bytes as salt.

Shorter call data is out of scope here.

The rest is the init code, and the run returns the new address, reverts with no data, or halts.

Source: [EIP-7997, Specification][eip-7997].

[eip-7997]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7997.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm.DeterministicFactory

open EthLib.Base (Address Fork U256 toAddressMasked toAddressMasked_toU256)
open EthLib.Execution.Evm.Logic
open GasCosts

/-- The runtime code of the factory, 69 bytes, as [EIP-7997][eip-7997] gives it.

The address of the factory and its account in the state are out of scope here.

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
      refine .inr (.inr ⟨_, _, _, rfl, rfl, rfl, rfl, fun child after resumed => ?_⟩)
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
        ⟨caller, sent, resume, rfl, -, -, -, resumed⟩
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
        ⟨caller, message, resume, rfl, hvalue, hinit, htarget, resumed⟩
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

end EthLib.Execution.Evm.DeterministicFactory
