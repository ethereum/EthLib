module

public import EthLib.Execution.Proofs.Evm.Logic.Triple
public import EthLib.Execution.Proofs.Evm.Logic.Wp
public import EthLib.Base.Proofs.Fork
public import EthLib.Execution.Proofs.Evm.Instructions.StackOnly

/-!
# Proofs: steps of straight-line bytecode, one opcode at a time

A proof about bytecode runs it one opcode at a time.

The lemmas here turn each kind of step into one equation.

They take the frame as it is, with its fields named, so a proof never unfolds a whole frame.

This keeps the terms of a long run small: each step rewrites a few fields of the last frame.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A step runs the instruction of the byte at the program counter -/

/-- A running frame steps to the frame that the instruction of its opcode gives. -/
theorem Step.of_instruction {evm after : Evm fork Meter} {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} (running : evm.running = true)
    (h : evm.pc < evm.code.size) (decoded : Op.ofByte fork evm.code[evm.pc] = some op)
    (hrun : instruction fork op = some run)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true)
    (ok : run evm = .ok after) : Step fork evm after :=
  -- The frame meets the weakest precondition of the opcode for the frame that it gives.
  --
  -- So one step reaches that frame.
  let ⟨_, step, same⟩ := (wp_iff_step (runChild := noMessage) (Q := (· = after)) running h
    decoded hrun admitted).mp ((wp_iff_ends h decoded hrun admitted).mpr (by rw [ok]; rfl))
  same ▸ step

/-- The same step, with the code, the program counter and the byte given apart from the frame.

A proof about a fixed code gives these as facts, so it never rewrites inside the frame. -/
theorem Step.of_code {evm after : Evm fork Meter} {code : ByteArray} {pc : Nat} {byte : UInt8}
    {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (running : evm.running = true) (hcode : evm.code = code) (hpc : evm.pc = pc)
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run)
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true)
    (ok : run evm = .ok after) : Step fork evm after := by
  subst hcode hpc
  exact Step.of_instruction running hlt (by rw [hbyte]; exact decoded) hrun admitted ok

/-- A frame whose instruction pays `cost`, then gives `next gas`, steps there or runs out of gas. -/
theorem Step.of_charge [LawfulGasMeter Meter] {evm : Evm fork Meter} {code : ByteArray} {pc : Nat}
    {byte : UInt8} {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {cost : Nat} {next : Meter → Evm fork Meter}
    -- The frame runs, with the code `code` and the program counter `pc`.
    (running : evm.running = true) (hcode : evm.code = code) (hpc : evm.pc = pc)
    -- The byte at `pc` is the opcode `op`.
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` is `run`.
    (hrun : instruction fork op = some run)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true)
    -- The instruction charges `cost`, and on success gives the frame `next gas`.
    (paid : run evm = (GasMeter.charge evm.gas cost).map next) :
    -- A charge fails only out of gas, which halts the frame,
    Step fork evm (exceptionalHalt evm .outOfGas) ∨
      -- or it leaves `gas`, and the frame steps to `next gas`.
      ∃ gas, GasMeter.charge evm.gas cost = .ok gas ∧ Step fork evm (next gas) := by
  subst hcode hpc
  have decoded' : Op.ofByte fork evm.code[evm.pc] = some op := by rw [hbyte]; exact decoded
  cases hc : GasMeter.charge evm.gas cost with
  | error e =>
    obtain rfl := LawfulGasMeter.charge_error hc
    refine .inl (Step.halt running ?_ rfl)
    rw [step_of_instruction hlt decoded' hrun admitted, paid, hc]
    rfl
  | ok gas =>
    exact .inr ⟨gas, rfl,
      Step.of_instruction running hlt decoded' hrun admitted (by rw [paid, hc]; rfl)⟩

/-- A byte whose opcode a fork has decodes to that opcode at the fork. -/
theorem ofByte_of_decode {byte : UInt8} {op : Op} (h : Op.decode byte = some op)
    (since : op.since ≤ fork) : Op.ofByte fork byte = some op := by
  simp [Op.ofByte, h, Option.filter, since]

/-! ## The instruction table -/

/-- PUSHn runs the push of its `n` bytes. -/
theorem instruction_push (n : Fin 33) :
    instruction (Meter := Meter) fork (.push n) = some (pushN n) := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- MSTORE runs the store of a word to memory. -/
theorem instruction_mstore : instruction (Meter := Meter) fork .mstore = some mstoreStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- RETURN runs the halt with output. -/
theorem instruction_return : instruction (Meter := Meter) fork .«return» = some returnStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-! ## The instructions, with one counter of gas

That is the meter of every fork before Glamsterdam.

At a later fork the equations hold of that meter, not of the meter of the fork.
-/

/-- PUSHn, for `n` from 1, with the gas and the room for one word: it pays 3 and pushes `n` bytes.

It then skips those bytes of code. -/
theorem pushN_nat {evm : Evm fork Nat} {n : Fin 33} (hn : n.val ≠ 0)
    (hgas : OPCODE_PUSH ≤ evm.gas) (hstack : evm.stack.val.length < STACK_LIMIT) :
    pushN n evm = .ok { evm with
      stack := ⟨pushData evm.code evm.pc n :: evm.stack.val, hstack⟩,
      gas := evm.gas - OPCODE_PUSH, pc := evm.pc + (1 + n) } := by
  rw [pushN_of_length_lt hstack]
  simp [hn, GasMeter.charge, Nat.not_lt.mpr hgas, Except.map]

/-! ## Rules for the opcodes of a code

A rule for an opcode is a triple from one frame of a code to the next.

A run of straight-line code is a sequence of such rules, so each rule is checked once on its own.
-/

/-- A running frame of a code, at a program counter, with a stack, a memory and some gas.

It names every field of the frame, so each step rewrites a few fields of the last frame. -/
def At (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256)
    (memory : ByteArray) (gas : Nat) (state : State.TransactionState) (substate : Substate)
    (returnData : ByteArray) (evm : Evm fork Nat) : Prop :=
  -- It holds the flags of the jump destinations of its code, and its message.
  --
  -- The interpreter sets the code, the flags and the message when it starts a frame.
  --
  -- No step changes them, so they stay the same along a run.
  evm.code = code ∧ evm.validJumpDestinations = validJumpDestinations code ∧
    evm.message = message ∧ evm.pc = pc ∧ evm.stack.val = stack ∧ evm.memory = memory ∧
    -- The error of the frame is none, and its output is empty.
    evm.gas = gas ∧ evm.running = true ∧ evm.error = none ∧ evm.output = .empty ∧
    -- It also names the state and the substate.
    --
    -- It names the return data that the last call or creation of the frame gave back.
    evm.state = state ∧ evm.substate = substate ∧ evm.returnData = returnData

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The rule of an opcode, from the instruction that its byte runs on a frame of the code. -/
theorem At.rule {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)} {post : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    (h : ∀ evm, At code message pc stack memory gas state substate returnData evm →
      ∃ after, run evm = .ok after ∧ post after) :
    Hoare fork (At code message pc stack memory gas state substate returnData) post := by
  -- Each frame meets the weakest precondition of the opcode, since its instruction ends in `post`.
  refine Hoare.of_wp hrun (fun evm hp => hp.2.2.1 ▸ admitted) fun evm hp => ?_
  obtain ⟨after, ok, hpost⟩ := h evm hp
  obtain ⟨hcode, -, hmsg, hpc, -, -, -, running, -⟩ := hp
  subst hcode hpc
  have hdec : Op.ofByte fork evm.code[evm.pc] = some op := by rw [hbyte]; exact decoded
  exact ⟨running, hlt, hdec,
    (wp_iff_ends hlt hdec hrun (hmsg ▸ admitted)).mpr (by rw [ok]; exact hpost)⟩

/-- The byte `0x5f + n`, for `n` from 1 to 32, decodes as PUSHn. -/
theorem decode_push (n : Fin 33) (hn : n.val ≠ 0) :
    Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n) := by
  revert hn
  revert n
  decide

end EthLib.Execution.Evm.Logic
