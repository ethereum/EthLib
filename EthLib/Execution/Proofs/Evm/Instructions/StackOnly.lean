module

public import EthLib.Execution.Evm.Instructions.StackOnly
public import EthLib.Execution.Proofs.Evm.Machine.Memory
public import EthLib.Execution.Proofs.Evm.Instructions.StackN
public import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: `Evm.Instructions.StackOnly`

This file covers the stack instructions, among them POP, PUSH, DUP, SWAP and EXP.

It also covers KECCAK256.

None of these instructions changes the message, the state or the substate of the frame.

Each of them keeps the size of memory a multiple of 32.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 byteAtOrZero_append_zeros)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- PUSH reads the code past its end as zeros, so zeros appended to the code change nothing. -/
theorem pushData_append_zeros (code : ByteArray) (pc n k : Nat) :
    pushData (code ++ ByteArray.mk (Array.replicate k 0)) pc n = pushData code pc n := by
  simp only [pushData, bufferRead_eq, byteAtOrZero_append_zeros]

/-- DUP(n + 1) that pays fails with an underflow on a stack of at most `n` words. -/
theorem dupN_of_length_le {n : Fin 16} {evm : Evm fork Meter} {gas : Meter}
    (paid : GasMeter.charge evm.gas OPCODE_DUP = .ok gas) (h : evm.stack.val.length ≤ n) :
    dupN n evm = .error .stackUnderflow := by
  simp [dupN, chargeGas, paid, bind, Except.bind, pure, Except.pure,
    List.getElem?_eq_none_iff.mpr h]

/-- DUP(n + 1) on a stack with `x` at depth `n` and room for one more word: pay, then push `x`. -/
theorem dupN_of_getElem? {n : Fin 16} {evm : Evm fork Meter} {x : U256}
    (h : evm.stack.val[n.val]? = some x) (room : evm.stack.val.length < STACK_LIMIT) :
    dupN n evm = (GasMeter.charge evm.gas OPCODE_DUP).map fun gas =>
      { evm with stack := ⟨x :: evm.stack.val, room⟩, gas, pc := evm.pc + 1 } := by
  have full : ¬evm.stack.val.length = STACK_LIMIT := Nat.ne_of_lt room
  rcases hc : GasMeter.charge evm.gas OPCODE_DUP with _ | _ <;>
    simp [hc, dupN, chargeGas, bind, Except.bind, pure, Except.pure, Except.map, h, pushWord,
      Stack.push, full, advance]

/-- SWAP(n + 1) that pays fails with an underflow on a stack of at most `n + 1` words. -/
theorem swapN_of_length_le {n : Fin 16} {evm : Evm fork Meter} {gas : Meter}
    (paid : GasMeter.charge evm.gas OPCODE_SWAP = .ok gas) (h : evm.stack.val.length ≤ n + 1) :
    swapN n evm = .error .stackUnderflow := by
  rcases hs : evm.stack with ⟨_ | ⟨top, rest⟩, _⟩
  · simp [swapN, chargeGas, paid, bind, Except.bind, pure, Except.pure, hs]
  · rw [hs] at h
    simp only [List.length_cons] at h
    simp [swapN, chargeGas, paid, bind, Except.bind, pure, Except.pure, hs,
      List.getElem?_eq_none_iff.mpr (show rest.length ≤ n.val by omega)]

/-- SWAP(n + 1) on a stack with `top` on top and `x` at depth `n + 1`: pay, then exchange them. -/
theorem swapN_of_getElem? {n : Fin 16} {evm : Evm fork Meter} {top x : U256} {rest : List U256}
    -- The stack holds `top` on top of `rest`.
    (h : evm.stack.val = top :: rest)
    -- The word at depth `n` of `rest` is `x`.
    (hx : rest[n.val]? = some x) :
    -- The step charges the price of SWAP, and on success it gives the frame below.
    swapN n evm = (GasMeter.charge evm.gas OPCODE_SWAP).map fun gas =>
      { evm with
        -- The stack holds `x` on top, and `top` in place of `x`.
        stack := ⟨x :: rest.set n.val top, by
          -- The new stack is as long as the old one, so it stays within the limit.
          have := evm.stack.property
          rw [h] at this
          simpa using this⟩,
        -- The gas is what remains after the charge.
        gas,
        -- The program counter moves past the opcode.
        pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨top :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  rcases hc : GasMeter.charge evm.gas OPCODE_SWAP with _ | _ <;>
    simp [hc, swapN, chargeGas, bind, Except.bind, pure, Except.pure, Except.map, hstack, hx,
      advance]

/-- POP on a stack with `x` on top: pay, then drop `x`. -/
theorem popStep_cons {evm : Evm fork Meter} {x : U256} {rest : List U256}
    -- The stack holds `x` on top of `rest`.
    (h : evm.stack.val = x :: rest) :
    -- The step charges the price of POP, and on success it gives the frame below.
    popStep evm = (GasMeter.charge evm.gas OPCODE_POP).map fun gas =>
      { evm with
        -- The stack is `rest`.
        stack := ⟨rest, by
          -- The new stack is shorter than the old one, so it stays within the limit.
          have := evm.stack.property
          rw [h, List.length_cons] at this
          omega⟩,
        -- The gas is what remains after the charge.
        gas,
        -- The program counter moves past the opcode.
        pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨x :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [popStep, popWord, chargeGas, hstack, Stack.pop]
  rcases hc : GasMeter.charge evm.gas OPCODE_POP with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, advance]

/-- PUSHn, for each width from 0 to 32, on a stack with room: pay, then push the next `n` bytes. -/
theorem pushN_of_length_lt {n : Fin 33} {evm : Evm fork Meter}
    -- The stack holds fewer words than the limit.
    (room : evm.stack.val.length < STACK_LIMIT) :
    -- PUSH0 pays the price of PUSH0, the other widths the price of PUSH, then the frame below.
    pushN n evm = (GasMeter.charge evm.gas (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH)).map
      fun gas =>
        { evm with
          -- The next `n` bytes of code are pushed as one big-endian word.
          stack := ⟨pushData evm.code evm.pc n :: evm.stack.val, room⟩,
          -- The gas is what remains after the charge.
          gas,
          -- The program counter moves past the opcode and its `n` bytes.
          pc := evm.pc + (1 + n) } := by
  have full : ¬evm.stack.val.length = STACK_LIMIT := Nat.ne_of_lt room
  unfold pushN
  generalize (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) = price
  rcases hc : GasMeter.charge evm.gas price with _ | _ <;>
    simp [hc, chargeGas, bind, Except.bind, pure, Except.pure, Except.map, pushWord,
      Stack.push, full, advance]

/-- EXP pays its base price and its price per byte of the exponent, which the fork sets. -/
theorem expStep_of_cons {fork : Fork} {evm : Evm fork Meter} {base exponent : U256}
    -- Let `rest` be the words below the operands.
    {rest : List U256}
    -- The stack holds the base and the exponent on top of `rest`.
    (h : evm.stack.val = base :: exponent :: rest) :
    -- The step charges the base price and the price per byte of the exponent of the fork.
    expStep fork evm = (GasMeter.charge evm.gas
      (OPCODE_EXP_BASE + (gasSchedule fork).OPCODE_EXP_PER_BYTE * exponentBytes exponent)).map
        fun gas =>
      { evm with
        -- The two operands are replaced by the base raised to the exponent.
        stack := ⟨exp base exponent :: rest,
          length_cons_le (dropped := [base, exponent]) h (by simp)⟩,
        -- The gas is what remains after the charge.
        gas,
        -- The program counter moves past the opcode.
        pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨base :: exponent :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := base) (dropped := [base, exponent]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [expStep, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas
      (OPCODE_EXP_BASE + (gasSchedule fork).OPCODE_EXP_PER_BYTE * exponentBytes exponent) with
    _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- From Spurious Dragon, EXP costs 10 plus 50 per byte of the exponent, by EIP-160. -/
theorem expStep_cons {fork : Fork} (hfork : fork ≥ .spuriousDragon) {evm : Evm fork Meter}
    {base exponent : U256} {rest : List U256} (h : evm.stack.val = base :: exponent :: rest) :
    expStep fork evm = (GasMeter.charge evm.gas (10 + 50 * exponentBytes exponent)).map fun gas =>
      { evm with
        stack := ⟨exp base exponent :: rest,
          length_cons_le (dropped := [base, exponent]) h (by simp)⟩,
        gas, pc := evm.pc + 1 } := by
  have price : OPCODE_EXP_BASE + (gasSchedule fork).OPCODE_EXP_PER_BYTE * exponentBytes exponent =
      10 + 50 * exponentBytes exponent := by
    simp [OPCODE_EXP_BASE, gasSchedule, hfork]
  rw [expStep_of_cons h, price]

/-- KECCAK256 pays its price on the hashed bytes, plus the growth of memory to hold them. -/
theorem keccak256Step_cons {evm : Evm fork Meter} {start size : U256} {rest : List U256}
    -- The stack holds the start and the size of the range on top of `rest`.
    (h : evm.stack.val = start :: size :: rest) :
    -- KECCAK256 runs as below.
    keccak256Step evm =
      -- The step pays 30 gas, 6 gas per hashed word and the growth of memory.
      (GasMeter.charge evm.gas (keccak256Cost size +
        (extendMemory evm.memory.size [(start, size)]).cost)).map fun gas =>
        -- The new memory `memory` is the old one grown for the range.
        let memory :=
          memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy
        { evm with
          -- The two operands are replaced by the hash of the range in `memory`.
          stack := ⟨keccak (memoryReadBytes memory start.toNat size.toNat) :: rest,
            length_cons_le (dropped := [start, size]) h (by simp)⟩,
          -- The frame takes `memory` and the gas that remains after the charge.
          memory, gas,
          -- The program counter moves past the opcode.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨start :: size :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := start) (dropped := [start, size]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [keccak256Step, popWord, chargeGasAndMemory, chargeGas, pushWord, advance, hstack,
    Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas (keccak256Cost size +
      (extendMemory evm.memory.size [(start, size)]).cost) with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- KECCAK256 on a range that needs no growth pays only its price and keeps memory. -/
theorem keccak256Step_of_extendMemory_eq_zero {evm : Evm fork Meter} {start size : U256}
    -- Let `rest` be the words below the operands.
    {rest : List U256}
    -- The stack holds the start and the size of the range on top of `rest`.
    (h : evm.stack.val = start :: size :: rest)
    -- The growth of memory for the range costs nothing and adds no bytes.
    (noGrowth : extendMemory evm.memory.size [(start, size)] = ⟨0, 0⟩) :
    -- KECCAK256 runs as below.
    keccak256Step evm =
      -- The step pays 30 gas and 6 gas per hashed word, and on success gives the frame below.
      (GasMeter.charge evm.gas (keccak256Cost size)).map fun gas =>
        { evm with
          -- The two operands are replaced by the hash of the range in the old memory.
          stack := ⟨keccak (memoryReadBytes evm.memory start.toNat size.toNat) :: rest,
            length_cons_le (dropped := [start, size]) h (by simp)⟩,
          -- The gas is what remains after the charge.
          gas,
          -- The program counter moves past the opcode.
          pc := evm.pc + 1 } := by
  rw [keccak256Step_cons h, noGrowth]
  simp only [Nat.add_zero, memoryExtend_zero]

/-- After DUP succeeds, the state has updated gas and stack, and its PC advances by one. -/
private theorem dupN_eq_ok {n : Fin 16} {evm after : Evm fork Meter}
    (h : dupN n evm = .ok after) :
    ∃ stack gas, after = advance { evm with gas, stack } := by
  obtain ⟨_, hc, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨gas, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
  split at h <;> try contradiction
  obtain ⟨_, hp, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨stack, -, hp⟩ := Base.bind_ok_iff.mp hp
  cases hp
  cases h
  exact ⟨stack, gas, rfl⟩

/-- After SWAP succeeds, the state has updated gas and stack, and its PC advances by one. -/
private theorem swapN_eq_ok {n : Fin 16} {evm after : Evm fork Meter}
    (h : swapN n evm = .ok after) :
    ∃ stack gas, after = advance { evm with gas, stack } := by
  obtain ⟨_, hc, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨gas, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
  split at h <;> try contradiction
  split at h <;> cases h
  exact ⟨_, gas, rfl⟩

/-- Each stack instruction, and KECCAK256, keeps the message, state, substate and code. -/
theorem stackOnlyStep_sameContext {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : stackOnlyStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : SameContext evm after := by
  cases op <;> simp only [stackOnlyStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | exact dupnStep_sameContext h
    | exact swapnStep_sameContext h
    | exact exchangeStep_sameContext h
    | exact unaryOp_sameContext h
    | exact binaryOp_sameContext h
    | exact ternaryOp_sameContext h
    | skip
  case exp | keccak256 =>
    simp only [expStep, keccak256Step] at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    first
      | exact ((((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
          (chargeGas_sameContext h3)).trans (pushWord_sameContext h4)).advance
      | exact ((((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
          (chargeGasAndMemory_sameContext h3)).trans (pushWord_sameContext h4)).advance
  case pop =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((popWord_sameContext h1).trans (chargeGas_sameContext h2)).advance
  case push =>
    obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((chargeGas_sameContext h1).trans (pushWord_sameContext h2)).advance _
  case dup =>
    obtain ⟨_, _, rfl⟩ := dupN_eq_ok h
    exact ⟨rfl, rfl, rfl, rfl⟩
  case swap =>
    obtain ⟨_, _, rfl⟩ := swapN_eq_ok h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Each stack instruction, and KECCAK256, keeps the size of memory a multiple of 32. -/
theorem size_stackOnlyStep_mod {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : stackOnlyStep fork op = some step) {evm after : Evm fork Meter}
    (hmod : evm.memory.size % 32 = 0) (h : step evm = .ok after) :
    after.memory.size % 32 = 0 := by
  suffices keep : op ≠ .keccak256 → after.memory = evm.memory by
    by_cases hk : op = .keccak256
    · subst hk
      simp only [stackOnlyStep, Option.some.injEq] at hstep
      subst hstep
      obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
      cases h
      simp only [advance, memory_pushWord h4]
      refine size_chargeGasAndMemory_mod ?_ h3
      rw [(popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]
      exact hmod
    · rw [keep hk]
      exact hmod
  intro hk
  cases op <;> simp only [stackOnlyStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | exact absurd rfl hk
    | exact memory_dupnStep h
    | exact memory_swapnStep h
    | exact memory_exchangeStep h
    | exact memory_unaryOp h
    | exact memory_binaryOp h
    | exact memory_ternaryOp h
    | skip
  case exp =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance, memory_pushWord h4, memory_chargeGas h3, (popWord_eq_ok h2).2.1,
      (popWord_eq_ok h1).2.1]
  case pop =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance, memory_chargeGas h2, (popWord_eq_ok h1).2.1]
  case push =>
    obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance, memory_pushWord h2, memory_chargeGas h1]
  case dup =>
    obtain ⟨_, _, rfl⟩ := dupN_eq_ok h
    rfl
  case swap =>
    obtain ⟨_, _, rfl⟩ := swapN_eq_ok h
    rfl

end EthLib.Execution.Evm
