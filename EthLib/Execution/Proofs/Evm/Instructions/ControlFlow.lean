module

public import EthLib.Execution.Evm.Instructions.ControlFlow
public import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
public import EthLib.Execution.Proofs.Evm.Machine.JumpDest
public import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: `Evm.Instructions.ControlFlow`

This file covers the instructions of control flow: STOP, JUMP, JUMPI, JUMPDEST, PC and GAS.

None of them changes the message, the state, the substate or memory of the frame.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 byteAtOrZero)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- JUMP that pays fails exactly when its destination is not valid. -/
theorem jumpStep_eq_error_iff {evm : Evm fork Meter} {destination : U256} {rest : List U256}
    {gas : Meter} (h : evm.stack.val = destination :: rest)
    (paid : GasMeter.charge evm.gas OPCODE_JUMP = .ok gas) :
    jumpStep evm = .error (.invalidJumpDest destination.toNat) ↔
      isValidJumpDest evm.validJumpDestinations destination.toNat = false := by
  have hstack : evm.stack = ⟨destination :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [jumpStep, popWord, chargeGas, hstack, Stack.pop]
  cases hv : isValidJumpDest evm.validJumpDestinations destination.toNat <;>
    simp [paid, hv, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- JUMP that pays, to a valid destination, moves the program counter there. -/
theorem jumpStep_of_isValidJumpDest {evm : Evm fork Meter} {destination : U256} {rest : List U256}
    {gas : Meter}
    -- The stack holds the destination on top of `rest`.
    (h : evm.stack.val = destination :: rest)
    -- The frame pays the price of JUMP and keeps `gas`.
    (paid : GasMeter.charge evm.gas OPCODE_JUMP = .ok gas)
    -- The destination is flagged as a valid jump destination of the frame.
    (valid : isValidJumpDest evm.validJumpDestinations destination.toNat = true) :
    -- The step succeeds with the frame below.
    jumpStep evm = .ok { evm with
      -- The destination leaves the stack.
      stack := ⟨rest, by
        -- The new stack is shorter than the old one, so it stays within the limit.
        have := evm.stack.property
        rw [h, List.length_cons] at this
        omega⟩,
      -- The gas left is `gas`.
      gas,
      -- The program counter moves to the destination.
      pc := destination.toNat } := by
  have hstack : evm.stack = ⟨destination :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp [jumpStep, popWord, chargeGas, hstack, Stack.pop, paid, valid, bind, Except.bind, pure,
    Except.pure]

/-- JUMPI with a zero condition pays, then goes to the next opcode, whatever the destination. -/
theorem jumpiStep_zero {evm : Evm fork Meter} {destination : U256} {rest : List U256}
    -- The stack holds the destination, then the condition 0, on top of `rest`.
    (h : evm.stack.val = destination :: 0 :: rest) :
    -- The step charges the price of JUMPI, and on success gives the frame below.
    jumpiStep evm = (GasMeter.charge evm.gas OPCODE_JUMPI).map fun gas =>
      -- Every other field of the frame stays.
      { evm with
        -- Both words leave the stack.
        stack := ⟨rest, by
          -- The new stack is shorter than the old one, so it stays within the limit.
          have := evm.stack.property
          rw [h, List.length_cons, List.length_cons] at this
          omega⟩,
        -- The gas left is what remains after the charge.
        gas,
        -- The program counter moves to the next opcode.
        pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨destination :: 0 :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [jumpiStep, popWord, chargeGas, hstack, Stack.pop]
  rcases hc : GasMeter.charge evm.gas OPCODE_JUMPI with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, advance]

/-- JUMPI with a nonzero condition that pays fails exactly when the destination is not valid. -/
theorem jumpiStep_eq_error_iff {evm : Evm fork Meter} {destination condition : U256}
    {rest : List U256} {gas : Meter} (h : evm.stack.val = destination :: condition :: rest)
    (nonzero : condition ≠ 0) (paid : GasMeter.charge evm.gas OPCODE_JUMPI = .ok gas) :
    jumpiStep evm = .error (.invalidJumpDest destination.toNat) ↔
      isValidJumpDest evm.validJumpDestinations destination.toNat = false := by
  have hstack : evm.stack = ⟨destination :: condition :: rest, h ▸ evm.stack.property⟩ :=
    Subtype.ext h
  -- The condition is the word 0 of `BitVec`, as the instruction compares it.
  have nz : ¬condition = 0#256 := nonzero
  simp only [jumpiStep, popWord, chargeGas, hstack, Stack.pop]
  cases hv : isValidJumpDest evm.validJumpDestinations destination.toNat <;>
    simp [paid, hv, nz, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

omit [GasMeter Meter] in
/-- STOP halts the frame and moves past the opcode, at no price. -/
theorem stopStep_eq (evm : Evm fork Meter) :
    stopStep evm = .ok { evm with running := false, pc := evm.pc + 1 } := rfl

/-- JUMPDEST pays, then goes to the next opcode. -/
theorem jumpdestStep_eq (evm : Evm fork Meter) :
    jumpdestStep evm = (GasMeter.charge evm.gas OPCODE_JUMPDEST).map fun gas =>
      { evm with gas, pc := evm.pc + 1 } := by
  rcases hc : GasMeter.charge evm.gas OPCODE_JUMPDEST with _ | _ <;>
    simp [hc, jumpdestStep, chargeGas, bind, Except.bind, pure, Except.pure, Except.map, advance]

/-- PC on a stack with room: pay, then push the program counter of the opcode. -/
theorem controlFlowStep_pc_of_length_lt
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The step is the one of PC in the table of control flow.
    (hstep : controlFlowStep .pc = some step)
    {evm : Evm fork Meter}
    -- The stack holds fewer words than its limit.
    (room : evm.stack.val.length < STACK_LIMIT) :
    -- The step charges the price of PC, and on success gives the frame below.
    step evm = (GasMeter.charge evm.gas OPCODE_PC).map fun gas =>
      -- Every other field of the frame stays.
      { evm with
        -- The gas left is what remains after the charge.
        gas
        -- The program counter of the opcode is pushed on the stack.
        stack := ⟨BitVec.ofNat 256 evm.pc :: evm.stack.val, room⟩
        -- The program counter moves to the next opcode.
        pc := evm.pc + 1 } := by
  simp only [controlFlowStep, Option.some.injEq] at hstep
  subst hstep
  exact readFrame_of_length_lt room

/-- GAS on a stack with room: pay, then push the gas left after that price. -/
theorem controlFlowStep_gas_of_length_lt
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The step is the one of GAS in the table of control flow.
    (hstep : controlFlowStep .gas = some step)
    {evm : Evm fork Meter}
    -- The stack holds fewer words than its limit.
    (room : evm.stack.val.length < STACK_LIMIT) :
    -- The step charges the price of GAS, and on success gives the frame below.
    step evm = (GasMeter.charge evm.gas OPCODE_GAS).map fun gas =>
      -- Every other field of the frame stays.
      { evm with
        -- The gas left is what remains after the charge.
        gas
        -- The gas left after the charge is pushed on the stack.
        stack := ⟨BitVec.ofNat 256 (GasMeter.gasLeft gas) :: evm.stack.val, room⟩
        -- The program counter moves to the next opcode.
        pc := evm.pc + 1 } := by
  simp only [controlFlowStep, Option.some.injEq] at hstep
  subst hstep
  exact readFrame_of_length_lt room

/-- JUMPI with a nonzero condition that pays, to a valid destination, jumps there. -/
theorem jumpiStep_of_isValidJumpDest {evm : Evm fork Meter} {destination condition : U256}
    {rest : List U256} {gas : Meter}
    -- The stack holds the destination, then the condition, on top of `rest`.
    (h : evm.stack.val = destination :: condition :: rest)
    -- The condition is not zero.
    (nonzero : condition ≠ 0)
    -- The frame pays the price of JUMPI and keeps `gas`.
    (paid : GasMeter.charge evm.gas OPCODE_JUMPI = .ok gas)
    -- The destination is flagged as a valid jump destination of the frame.
    (valid : isValidJumpDest evm.validJumpDestinations destination.toNat = true) :
    -- The step succeeds with the frame below.
    jumpiStep evm = .ok { evm with
      -- Both words leave the stack.
      stack := ⟨rest, by
        -- The new stack is shorter than the old one, so it stays within the limit.
        have := evm.stack.property
        rw [h, List.length_cons, List.length_cons] at this
        omega⟩,
      -- The gas left is `gas`.
      gas,
      -- The program counter moves to the destination.
      pc := destination.toNat } := by
  have hstack : evm.stack = ⟨destination :: condition :: rest, h ▸ evm.stack.property⟩ :=
    Subtype.ext h
  have nz : ¬condition = 0#256 := nonzero
  simp [jumpiStep, popWord, chargeGas, hstack, Stack.pop, paid, valid, nz, bind, Except.bind, pure,
    Except.pure]

/-- With the flags of its code, JUMP that pays fails exactly off the JUMPDEST opcodes. -/
theorem jumpStep_eq_error_iff_of_code {evm : Evm fork Meter} {destination : U256}
    {rest : List U256} {gas : Meter}
    -- The jump flags of the frame are the ones scanned from its code.
    (flags : evm.validJumpDestinations = validJumpDestinations evm.code)
    -- The stack holds the destination on top of `rest`.
    (h : evm.stack.val = destination :: rest)
    -- The frame pays the price of JUMP and keeps `gas`.
    (paid : GasMeter.charge evm.gas OPCODE_JUMP = .ok gas) :
    -- The step fails with an invalid destination exactly when the next two facts do not both hold.
    jumpStep evm = .error (.invalidJumpDest destination.toNat) ↔
      -- The destination starts an opcode of the code, not push data.
      ¬(destination.toNat ∈ opcodePositions evm.code ∧
        -- The byte of the code at the destination is JUMPDEST.
        byteAtOrZero evm.code destination.toNat = JUMPDEST) := by
  rw [jumpStep_eq_error_iff h paid, flags, ← isValidJumpDest_iff, Bool.not_eq_true]

namespace ContextRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-- JUMP keeps the relation. -/
theorem jumpStep_keeps (rules : ContextRules R) {evm after : Evm fork Meter}
    (h : jumpStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  have paid := rules.trans (rules.popWord_keeps h1) (rules.charge h2)
  split at h
  · cases h
    exact rules.post paid
  · cases h

/-- JUMPI keeps the relation. -/
theorem jumpiStep_keeps (rules : ContextRules R) {evm after : Evm fork Meter}
    (h : jumpiStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  have paid := rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.popWord_keeps h2) (rules.charge h3))
  split at h
  · cases h
    exact rules.post paid
  · split at h
    · cases h
      exact rules.post paid
    · cases h

/-- JUMPDEST keeps the relation. -/
theorem jumpdestStep_keeps (rules : ContextRules R) {evm after : Evm fork Meter}
    (h : jumpdestStep evm = .ok after) : R evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.charge h1)

/-- Each instruction that moves or reads the program counter, and STOP, keeps the relation. -/
theorem controlFlowStep_keeps (rules : ContextRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : controlFlowStep op = some f) (h : f evm = .ok after) : R evm after := by
  cases op <;> simp only [controlFlowStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
  case stop =>
    cases h
    exact rules.post (rules.refl _)
  all_goals first
    | exact rules.readFrame_keeps h
    | exact rules.jumpStep_keeps h
    | exact rules.jumpiStep_keeps h
    | exact rules.jumpdestStep_keeps h

end ContextRules

/-- Each instruction of control flow keeps the message, the state, the substate and the code. -/
theorem controlFlowStep_sameContext {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : controlFlowStep op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : SameContext evm after :=
  ContextRules.sameContext.controlFlowStep_keeps hstep h

/-- Each instruction of control flow keeps memory. -/
theorem memory_controlFlowStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : controlFlowStep op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory :=
  ContextRules.memory.controlFlowStep_keeps hstep h

end EthLib.Execution.Evm
