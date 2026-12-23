module

public import EthLib.Execution.Proofs.Evm.Logic.NoAbort
public import EthLib.Execution.Proofs.Evm.Instructions.MemoryData
public import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Instructions.Return
public import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData

/-!
# Proofs: rules for the opcodes of a contract that reads its call data and uses its storage

A contract that answers a call reads its call data and its caller, compares and jumps.

It also hashes memory.

It then reads and writes its storage, and returns a word.

Each rule here is a triple for one opcode, from one running frame of a code to the next.

The rules rest on the effect of each instruction on the stack, as its proofs state it.

They work out the charge of one counter of gas, the meter of every fork before Glamsterdam.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address Bytes32)
open GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A triple whose postcondition holds of another memory, equal to the one it names. -/
theorem Hoare.memory_eq {P : Evm fork Nat → Prop} {code : ByteArray} {pc : Nat}
    {stack : List U256} {m m' : ByteArray} {gas : Nat} {st : State.TransactionState}
    {ss : Substate} (h : Hoare fork P (At code message pc stack m gas st ss returnData))
    (hm : m = m') :
    Hoare fork P (At code message pc stack m' gas st ss returnData) := hm ▸ h

/-- A triple whose postcondition holds of another gas, equal to the one it names. -/
theorem Hoare.gas_eq {P : Evm fork Nat → Prop} {code : ByteArray} {pc : Nat}
    {stack : List U256} {m : ByteArray} {gas gas' : Nat} {st : State.TransactionState}
    {ss : Substate} (h : Hoare fork P (At code message pc stack m gas st ss returnData))
    (hg : gas = gas') : Hoare fork P (At code message pc stack m gas' st ss returnData) := hg ▸ h

/-- A triple over the steps from frames monotone in gas, whose postcondition holds of equal gas. -/
theorem HoareG.gas_eq {P : Evm fork Nat → Prop} {code : ByteArray} {pc : Nat}
    {stack : List U256} {m : ByteArray} {gas gas' : Nat} {st : State.TransactionState}
    {ss : Substate} (h : HoareG fork P (At code message pc stack m gas st ss returnData))
    (hg : gas = gas') : HoareG fork P (At code message pc stack m gas' st ss returnData) :=
  hg ▸ h

/-! ## The instruction table -/

section Table

variable {Meter : Type} [GasMeter Meter]

/-- CALLDATALOAD runs the load of a word of the call data. -/
theorem instruction_calldataload :
    instruction (Meter := Meter) fork .calldataload = some calldataloadStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- CALLER runs the read of the caller of the message. -/
theorem instruction_caller : instruction (Meter := Meter) fork .caller =
    some (readFrame OPCODE_CALLER fun evm => evm.message.caller.toU256) := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- SHR runs the right shift. -/
theorem instruction_shr :
    instruction (Meter := Meter) fork .shr = some (binaryOp OPCODE_SHR bitwiseShr) := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- EQ runs the comparison for equality. -/
theorem instruction_eq :
    instruction (Meter := Meter) fork .eq = some (binaryOp OPCODE_EQ equal) := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- DUP(n + 1) runs the copy of the word at depth `n`. -/
theorem instruction_dup (n : Fin 16) :
    instruction (Meter := Meter) fork (.dup n) = some (dupN n) := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- KECCAK256 runs the hash of a range of memory. -/
theorem instruction_keccak256 :
    instruction (Meter := Meter) fork .keccak256 = some keccak256Step := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- JUMPI runs the conditional jump. -/
theorem instruction_jumpi : instruction (Meter := Meter) fork .jumpi = some jumpiStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- JUMPDEST runs the mark of a jump destination. -/
theorem instruction_jumpdest : instruction (Meter := Meter) fork .jumpdest = some jumpdestStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- SLOAD runs the read of a slot of storage. -/
theorem instruction_sload : instruction (Meter := Meter) fork .sload = some sloadStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- From Byzantium, REVERT runs the halt with output and the revert error. -/
theorem instruction_revert (h : .byzantium ≤ fork) :
    instruction (Meter := Meter) fork .revert = some revertStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep, h,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- ISZERO runs the test for zero. -/
theorem instruction_iszero :
    instruction (Meter := Meter) fork .iszero = some (unaryOp OPCODE_ISZERO isZero) := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- SUB runs the difference. -/
theorem instruction_sub :
    instruction (Meter := Meter) fork .sub = some (binaryOp OPCODE_SUB sub) := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- ADD runs the sum. -/
theorem instruction_add :
    instruction (Meter := Meter) fork .add = some (binaryOp OPCODE_ADD add) := by
  simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- MLOAD runs the read of a word of memory. -/
theorem instruction_mload : instruction (Meter := Meter) fork .mload = some mloadStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- JUMP runs the jump. -/
theorem instruction_jump : instruction (Meter := Meter) fork .jump = some jumpStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

end Table

/-- A charge that one counter of gas covers takes it from the counter. -/
theorem charge_nat {gas amount : Nat} (h : amount ≤ gas) :
    GasMeter.charge gas amount = .ok (gas - amount) := by
  simp [GasMeter.charge, Nat.not_lt.mpr h]

/-! ## The rules

Most rules here also hold over the steps from frames that are monotone in gas.

The rule over the steps of the logic then follows from that form.

If the instruction never aborts, a rule is first proved over steps that never abort with less gas.

The rule over the steps from frames that are monotone in gas then follows from it.
-/

/-- PUSHn, for the `n` from 1 that the byte at the program counter decodes to.

It pushes the word of the `n` bytes after it, for 3 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem push_of_decodeGA {byte : UInt8} {n : Fin 33} {word : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.push n)) (hn : n.val ≠ 0)
    (hword : pushData code pc n = word) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + (1 + n)) (word :: stack) memory (gas - 3) state substate
        returnData) := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  apply At.ruleGA hlt hbyte
    (ofByte_of_decode decoded (by simp [Op.since, hn', Fork.frontier_le])) (instruction_push n)
    (fun _ => rfl) (runMono_pushN n) (noAbort_pushN n)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  have hlen : evm.stack.val.length < STACK_LIMIT := by rw [hst]; exact hstack
  rw [pushN_nat hn (by rw [hg]; exact hgas) hlen]
  refine ⟨_, rfl, hcode, hj, hm, by simp [hpc], by simp [hst, hcode, hpc, hword], hmem,
    by simp [hg, OPCODE_PUSH, VERY_LOW], hrun, herr, hout, hs, hss, hrd⟩

/-- PUSHn, for the `n` from 1 that the byte at the program counter decodes to.

It pushes the word of the `n` bytes after it, for 3 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem push_of_decodeG {byte : UInt8} {n : Fin 33} {word : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.push n)) (hn : n.val ≠ 0)
    (hword : pushData code pc n = word) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + (1 + n)) (word :: stack) memory (gas - 3) state substate
        returnData) :=
  (push_of_decodeGA hlt hbyte decoded hn hword hgas hstack).toG

/-- PUSHn, for the `n` from 1 that the byte at the program counter decodes to.

It pushes the word of the `n` bytes after it, for 3 gas. -/
theorem push_of_decode {byte : UInt8} {n : Fin 33} {word : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.push n)) (hn : n.val ≠ 0)
    (hword : pushData code pc n = word) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + (1 + n)) (word :: stack) memory (gas - 3) state substate
        returnData) :=
  (push_of_decodeG hlt hbyte decoded hn hword hgas hstack).toHoare

/-- PUSHn, for `n` from 1, pushes the word of the `n` bytes after it, for 3 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem pushGA {n : Fin 33} {word : U256} (hn : n.val ≠ 0) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x5f + UInt8.ofNat n.val)
    (decoded : Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n))
    (hword : pushData code pc n = word) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + (1 + n)) (word :: stack) memory (gas - 3) state substate
        returnData) :=
  push_of_decodeGA hlt hbyte decoded hn hword hgas hstack

/-- PUSHn, for `n` from 1, pushes the word of the `n` bytes after it, for 3 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem pushG {n : Fin 33} {word : U256} (hn : n.val ≠ 0) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x5f + UInt8.ofNat n.val)
    (decoded : Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n))
    (hword : pushData code pc n = word) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + (1 + n)) (word :: stack) memory (gas - 3) state substate
        returnData) :=
  (pushGA hn hlt hbyte decoded hword hgas hstack).toG

/-- PUSHn, for `n` from 1, pushes the word of the `n` bytes after it, for 3 gas. -/
theorem push {n : Fin 33} {word : U256} (hn : n.val ≠ 0) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x5f + UInt8.ofNat n.val)
    (decoded : Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n))
    (hword : pushData code pc n = word) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + (1 + n)) (word :: stack) memory (gas - 3) state substate
        returnData) :=
  (pushG hn hlt hbyte decoded hword hgas hstack).toHoare

/-- PUSH1 pushes the byte after it and costs 3, with room on the stack.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem push1GA {byte : UInt8} (hlt : pc + 1 < code.size) (hop : code[pc]'(by omega) = 0x60)
    (hbyte : code[pc + 1] = byte) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) (BitVec.ofNat 256 byte.toNat :: stack) memory (gas - 3) state
        substate returnData) :=
  pushGA (n := 1) (by decide) (by omega) (by rw [hop]; decide) rfl
    (by simp [pushData, bufferRead_eq, Base.byteAtOrZero, hlt, hbyte,
      Base.ByteOrder.ofBE_eq_foldl]) hgas hstack

/-- PUSH1 pushes the byte after it and costs 3, with room on the stack.

It holds over the steps from frames that are monotone in gas. -/
theorem push1G {byte : UInt8} (hlt : pc + 1 < code.size) (hop : code[pc]'(by omega) = 0x60)
    (hbyte : code[pc + 1] = byte) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) (BitVec.ofNat 256 byte.toNat :: stack) memory (gas - 3) state
        substate returnData) :=
  (push1GA hlt hop hbyte hgas hstack).toG

/-- PUSH1 pushes the byte after it and costs 3, with room on the stack. -/
theorem push1 {byte : UInt8} (hlt : pc + 1 < code.size) (hop : code[pc]'(by omega) = 0x60)
    (hbyte : code[pc + 1] = byte) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 2) (BitVec.ofNat 256 byte.toNat :: stack) memory (gas - 3) state
        substate returnData) :=
  (push1G hlt hop hbyte hgas hstack).toHoare

/-- CALLDATALOAD on an offset puts the word of call data there in its place, for 3 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem calldataloadGA {start : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x35) (hgas : 3 ≤ gas) :
    HoareGA fork (At code message pc (start :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (loadWord message.calldata start.toNat 32 :: rest) memory
        (gas - 3) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .calldataload) rfl (Fork.frontier_le _))
    instruction_calldataload (fun _ => rfl) runMono_calldataload noAbort_calldataload
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [calldataloadStep_cons hst, charge_nat (by rw [hg]; exact hgas)]
  refine ⟨_, rfl, hcode, hj, hm, by simp [hpc], by simp [hm], hmem,
    by simp [hg, OPCODE_CALLDATALOAD, VERY_LOW], hrun, herr, hout, hs, hss, hrd⟩

/-- CALLDATALOAD on an offset puts the word of call data there in its place, for 3 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem calldataloadG {start : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x35) (hgas : 3 ≤ gas) :
    HoareG fork (At code message pc (start :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (loadWord message.calldata start.toNat 32 :: rest) memory
        (gas - 3) state substate returnData) :=
  (calldataloadGA hlt hbyte hgas).toG

/-- CALLDATALOAD on an offset puts the word of call data there in its place, for 3 gas. -/
theorem calldataload {start : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x35) (hgas : 3 ≤ gas) :
    Hoare fork (At code message pc (start :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (loadWord message.calldata start.toNat 32 :: rest) memory
        (gas - 3) state substate returnData) :=
  (calldataloadG hlt hbyte hgas).toHoare

/-- An opcode whose instruction reads the frame pushes the word it reads, and pays its price. -/
theorem push_of_readFrameGA {byte : UInt8} {op : Op} {cost : Nat} {f : Evm fork Nat → U256}
    -- Let `word` be the word that the read gives.
    {word : U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes as the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` pays `cost`, then pushes the word that `f` reads from the frame.
    (hrun : instruction (Meter := Nat) fork op = some (readFrame cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The read gives `word` on every frame with the code, the message, the counter and the memory.
    (hword : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.memory = memory → f evm = word)
    -- The frame holds at least `cost` gas.
    (hgas : cost ≤ gas)
    -- The stack holds fewer than 1024 words, so it has room for one more.
    (hstack : stack.length < STACK_LIMIT) :
    -- From the running frame at the counter, the steps reach a frame.
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      -- That frame is at the next instruction, with `word` pushed and `cost` paid.
      (At code message (pc + 1) (word :: stack) memory (gas - cost) state substate returnData) := by
  apply At.ruleGA_of_follows (never := noAbort_readFrame _ _) hlt hbyte decoded hrun
    admitted
  · rintro _ ⟨hcode, -, hm, hpc, -, hmem, -⟩ k low rfl
    exact follows_readFrame cost f fun g =>
      (hword { low with gas := g } hcode hm hpc hmem).trans (hword low hcode hm hpc hmem).symm
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [readFrame_of_length_lt (by rw [hst]; exact hstack), charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], by
      dsimp only
      rw [hword { evm with gas := evm.gas - cost } hcode hm hpc hmem, hst], hmem,
    by simp [hg], hrun, herr, hout, hs, hss, hrd⟩

/-- An opcode whose instruction reads the frame pushes the word it reads, and pays its price. -/
theorem push_of_readFrameG {byte : UInt8} {op : Op} {cost : Nat} {f : Evm fork Nat → U256}
    -- Let `word` be the word that the read gives.
    {word : U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes as the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` pays `cost`, then pushes the word that `f` reads from the frame.
    (hrun : instruction (Meter := Nat) fork op = some (readFrame cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The read gives `word` on every frame with the code, the message, the counter and the memory.
    (hword : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.memory = memory → f evm = word)
    -- The frame holds at least `cost` gas.
    (hgas : cost ≤ gas)
    -- The stack holds fewer than 1024 words, so it has room for one more.
    (hstack : stack.length < STACK_LIMIT) :
    -- From the running frame at the counter, the steps reach a frame.
    HoareG fork (At code message pc stack memory gas state substate returnData)
      -- That frame is at the next instruction, with `word` pushed and `cost` paid.
      (At code message (pc + 1) (word :: stack) memory (gas - cost) state substate returnData) :=
  (push_of_readFrameGA hlt hbyte decoded hrun admitted hword hgas hstack).toG

/-- An opcode whose instruction reads the frame pushes the word it reads, and pays its price. -/
theorem push_of_readFrame {byte : UInt8} {op : Op} {cost : Nat} {f : Evm fork Nat → U256}
    -- Let `word` be the word that the read gives.
    {word : U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes as the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` pays `cost`, then pushes the word that `f` reads from the frame.
    (hrun : instruction (Meter := Nat) fork op = some (readFrame cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The read gives `word` on every frame with the code, the message, the counter and the memory.
    (hword : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.memory = memory → f evm = word)
    -- The frame holds at least `cost` gas.
    (hgas : cost ≤ gas)
    -- The stack holds fewer than 1024 words, so it has room for one more.
    (hstack : stack.length < STACK_LIMIT) :
    -- From the running frame at the counter, the steps reach a frame.
    Hoare fork (At code message pc stack memory gas state substate returnData)
      -- That frame is at the next instruction, with `word` pushed and `cost` paid.
      (At code message (pc + 1) (word :: stack) memory (gas - cost) state substate returnData) :=
  (push_of_readFrameG hlt hbyte decoded hrun admitted hword hgas hstack).toHoare

/-- An instruction that reads a number below `2^256` reads it as a word. -/
private theorem readNumber_of_lt {Meter : Type} [GasMeter Meter] {cost : Nat}
    {value : Evm fork Meter → Nat} {evm : Evm fork Meter} (h : value evm < 2 ^ 256) :
    readNumber cost value evm = readFrame cost (fun _ => BitVec.ofNat 256 (value evm)) evm := by
  simp only [readNumber, h, ↓reduceIte]

/-- An opcode whose instruction reads a number pushes it as a word, and pays its price. -/
theorem push_of_readNumberG {byte : UInt8} {op : Op} {cost : Nat} {value : Evm fork Nat → Nat}
    -- Let `n` be the number that the read gives.
    {n : Nat}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes as the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` pays `cost` and pushes the number that `value` reads, if it fits.
    (hrun : instruction (Meter := Nat) fork op = some (readNumber cost value))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The read gives `n` on every frame with the code, the message, the counter and the memory.
    (hword : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.memory = memory → value evm = n)
    -- That number is less than `2^256`, or the instruction aborts.
    (hfit : n < 2 ^ 256)
    -- The frame holds at least `cost` gas.
    (hgas : cost ≤ gas)
    -- The stack holds fewer than 1024 words, so it has room for one more.
    (hstack : stack.length < STACK_LIMIT) :
    -- From the running frame at the counter, the steps reach a frame.
    HoareG fork (At code message pc stack memory gas state substate returnData)
      -- That frame is at the next instruction, with `n` pushed as a word and `cost` paid.
      (At code message (pc + 1) (BitVec.ofNat 256 n :: stack) memory (gas - cost) state substate
        returnData) := by
  apply At.ruleG_of_follows hlt hbyte decoded hrun admitted
  · -- The frame and the one with less gas read the same number, which fits a word.
    rintro _ ⟨hcode, -, hm, hpc, -, hmem, -⟩ k low rfl
    have same := hword low hcode hm hpc hmem
    have high := hword (addGas k low) hcode hm hpc hmem
    rw [readNumber_of_lt (same ▸ hfit), readNumber_of_lt (evm := addGas k low) (high ▸ hfit),
      same, high]
    exact follows_readFrame cost _ fun _ => rfl
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  have same := hword evm hcode hm hpc hmem
  rw [readNumber_of_lt (same ▸ hfit), readFrame_of_length_lt (by rw [hst]; exact hstack),
    charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], by
      dsimp only
      rw [same, hst], hmem,
    by simp [hg], hrun, herr, hout, hs, hss, hrd⟩

/-- An opcode whose instruction reads a number pushes it as a word, and pays its price. -/
theorem push_of_readNumber {byte : UInt8} {op : Op} {cost : Nat} {value : Evm fork Nat → Nat}
    -- Let `n` be the number that the read gives.
    {n : Nat}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes as the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` pays `cost` and pushes the number that `value` reads, if it fits.
    (hrun : instruction (Meter := Nat) fork op = some (readNumber cost value))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The read gives `n` on every frame with the code, the message, the counter and the memory.
    (hword : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.memory = memory → value evm = n)
    -- That number is less than `2^256`, or the instruction aborts.
    (hfit : n < 2 ^ 256)
    -- The frame holds at least `cost` gas.
    (hgas : cost ≤ gas)
    -- The stack holds fewer than 1024 words, so it has room for one more.
    (hstack : stack.length < STACK_LIMIT) :
    -- From the running frame at the counter, the steps reach a frame.
    Hoare fork (At code message pc stack memory gas state substate returnData)
      -- That frame is at the next instruction, with `n` pushed as a word and `cost` paid.
      (At code message (pc + 1) (BitVec.ofNat 256 n :: stack) memory (gas - cost) state substate
        returnData) :=
  (push_of_readNumberG hlt hbyte decoded hrun admitted hword hfit hgas hstack).toHoare

/-- CALLER pushes the address of the caller of the message as a word, for 2 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem callerGA (hlt : pc < code.size) (hbyte : code[pc] = 0x33) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.caller.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .caller) rfl (Fork.frontier_le _))
    instruction_caller (by simp [hpure]) (fun _ _ hm _ _ => by rw [hm]) hgas hstack

/-- CALLER pushes the address of the caller of the message as a word, for 2 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem callerG (hlt : pc < code.size) (hbyte : code[pc] = 0x33) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.caller.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  (callerGA hlt hbyte hgas hstack hpure).toG

/-- CALLER pushes the address of the caller of the message as a word, for 2 gas. -/
theorem caller (hlt : pc < code.size) (hbyte : code[pc] = 0x33) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.caller.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  (callerG hlt hbyte hgas hstack hpure).toHoare

/-- CALLVALUE pushes the value that the message sends, for 2 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem callvalueGA (hlt : pc < code.size) (hbyte : code[pc] = 0x34) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.value :: stack) memory (gas - 2) state substate
        returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .callvalue) rfl (Fork.frontier_le _))
    rfl (fun _ => rfl) (fun _ _ hm _ _ => by rw [hm]) hgas hstack

/-- CALLVALUE pushes the value that the message sends, for 2 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem callvalueG (hlt : pc < code.size) (hbyte : code[pc] = 0x34) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.value :: stack) memory (gas - 2) state substate
        returnData) :=
  (callvalueGA hlt hbyte hgas hstack).toG

/-- CALLVALUE pushes the value that the message sends, for 2 gas. -/
theorem callvalue (hlt : pc < code.size) (hbyte : code[pc] = 0x34) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.value :: stack) memory (gas - 2) state substate
        returnData) :=
  (callvalueG hlt hbyte hgas hstack).toHoare

/-- ADDRESS pushes the address of the current account as a word, for 2 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem addressGA (hlt : pc < code.size) (hbyte : code[pc] = 0x30) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on ADDRESS, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.currentTarget.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .address) rfl (Fork.frontier_le _))
    rfl (by simp [hpure]) (fun _ _ hm _ _ => by rw [hm]) hgas hstack

/-- ADDRESS pushes the address of the current account as a word, for 2 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem addressG (hlt : pc < code.size) (hbyte : code[pc] = 0x30) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on ADDRESS, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.currentTarget.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  (addressGA hlt hbyte hgas hstack hpure).toG

/-- ADDRESS pushes the address of the current account as a word, for 2 gas. -/
theorem address (hlt : pc < code.size) (hbyte : code[pc] = 0x30) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on ADDRESS, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.currentTarget.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  (addressG hlt hbyte hgas hstack hpure).toHoare

/-- ORIGIN pushes the address of the sender of the transaction as a word, for 2 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem originGA (hlt : pc < code.size) (hbyte : code[pc] = 0x32) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on ORIGIN, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.txEnv.origin.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .origin) rfl (Fork.frontier_le _))
    rfl (by simp [hpure]) (fun _ _ hm _ _ => by rw [hm]) hgas hstack

/-- ORIGIN pushes the address of the sender of the transaction as a word, for 2 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem originG (hlt : pc < code.size) (hbyte : code[pc] = 0x32) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on ORIGIN, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.txEnv.origin.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  (originGA hlt hbyte hgas hstack hpure).toG

/-- ORIGIN pushes the address of the sender of the transaction as a word, for 2 gas. -/
theorem origin (hlt : pc < code.size) (hbyte : code[pc] = 0x32) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT)
    -- A pure frame halts on ORIGIN, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (message.txEnv.origin.toU256 :: stack) memory (gas - 2) state
        substate returnData) :=
  (originG hlt hbyte hgas hstack hpure).toHoare

/-- CALLDATASIZE pushes the size of the call data, for 2 gas.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem calldatasizeGA (hlt : pc < code.size) (hbyte : code[pc] = 0x36) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 message.calldata.size :: stack) memory (gas - 2)
        state substate returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .calldatasize) rfl (Fork.frontier_le _))
    rfl (fun _ => rfl) (fun _ _ hm _ _ => by rw [hm]) hgas hstack

/-- CALLDATASIZE pushes the size of the call data, for 2 gas.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas. -/
theorem calldatasizeG (hlt : pc < code.size) (hbyte : code[pc] = 0x36) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 message.calldata.size :: stack) memory (gas - 2)
        state substate returnData) :=
  (calldatasizeGA hlt hbyte hgas hstack).toG

/-- CALLDATASIZE pushes the size of the call data, for 2 gas.

The word is the size modulo `2 ^ 256`. -/
theorem calldatasize (hlt : pc < code.size) (hbyte : code[pc] = 0x36) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 message.calldata.size :: stack) memory (gas - 2)
        state substate returnData) :=
  (calldatasizeG hlt hbyte hgas hstack).toHoare

/-- CODESIZE pushes the size of the code, for 2 gas.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem codesizeGA (hlt : pc < code.size) (hbyte : code[pc] = 0x38) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 code.size :: stack) memory (gas - 2) state
        substate returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .codesize) rfl (Fork.frontier_le _))
    rfl (fun _ => rfl) (fun _ hc _ _ _ => by rw [hc]) hgas hstack

/-- CODESIZE pushes the size of the code, for 2 gas.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas. -/
theorem codesizeG (hlt : pc < code.size) (hbyte : code[pc] = 0x38) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 code.size :: stack) memory (gas - 2) state
        substate returnData) :=
  (codesizeGA hlt hbyte hgas hstack).toG

/-- CODESIZE pushes the size of the code, for 2 gas.

The word is the size modulo `2 ^ 256`. -/
theorem codesize (hlt : pc < code.size) (hbyte : code[pc] = 0x38) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 code.size :: stack) memory (gas - 2) state
        substate returnData) :=
  (codesizeG hlt hbyte hgas hstack).toHoare

/-- PC pushes the program counter of the opcode, for 2 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem pc_ruleGA (hlt : pc < code.size) (hbyte : code[pc] = 0x58) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 pc :: stack) memory (gas - 2) state
        substate returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .pc) rfl (Fork.frontier_le _))
    rfl (fun _ => rfl) (fun _ _ _ hp _ => by rw [hp]) hgas hstack

/-- PC pushes the program counter of the opcode, for 2 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem pc_ruleG (hlt : pc < code.size) (hbyte : code[pc] = 0x58) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 pc :: stack) memory (gas - 2) state
        substate returnData) :=
  (pc_ruleGA hlt hbyte hgas hstack).toG

/-- PC pushes the program counter of the opcode, for 2 gas. -/
theorem pc_rule (hlt : pc < code.size) (hbyte : code[pc] = 0x58) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 pc :: stack) memory (gas - 2) state
        substate returnData) :=
  (pc_ruleG hlt hbyte hgas hstack).toHoare

/-- MSIZE pushes the size of the memory, for 2 gas.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem msizeGA (hlt : pc < code.size) (hbyte : code[pc] = 0x59) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 memory.size :: stack) memory (gas - 2) state
        substate returnData) :=
  push_of_readFrameGA hlt hbyte (ofByte_of_decode (op := .msize) rfl (Fork.frontier_le _))
    rfl (fun _ => rfl) (fun _ _ _ _ hmem => by rw [hmem]) hgas hstack

/-- MSIZE pushes the size of the memory, for 2 gas.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas. -/
theorem msizeG (hlt : pc < code.size) (hbyte : code[pc] = 0x59) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 memory.size :: stack) memory (gas - 2) state
        substate returnData) :=
  (msizeGA hlt hbyte hgas hstack).toG

/-- MSIZE pushes the size of the memory, for 2 gas.

The word is the size modulo `2 ^ 256`. -/
theorem msize (hlt : pc < code.size) (hbyte : code[pc] = 0x59) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 memory.size :: stack) memory (gas - 2) state
        substate returnData) :=
  (msizeG hlt hbyte hgas hstack).toHoare

/-- From Byzantium, RETURNDATASIZE pushes the size of the return data, for 2 gas, by EIP-211.

The frame keeps its return data.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem returndatasizeGA (hfork : .byzantium ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x3d) (hgas : 2 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 returnData.size :: stack) memory (gas - 2)
        state substate returnData) := by
  apply At.ruleGA_of_follows (never := noAbort_readFrame _ _)
    (run := readFrame OPCODE_RETURNDATASIZE fun evm => BitVec.ofNat 256 evm.returnData.size)
    hlt hbyte
    (ofByte_of_decode (op := .returndatasize) rfl hfork) rfl (fun _ => rfl)
  · rintro _ - k low rfl
    exact follows_readFrame _ _ fun _ => rfl
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  have ok := readFrame_of_length_lt (cost := OPCODE_RETURNDATASIZE)
    (value := fun evm => BitVec.ofNat 256 evm.returnData.size) (by rw [hst]; exact hstack)
  have hcost : OPCODE_RETURNDATASIZE = 2 := rfl
  rw [hcost, hg, charge_nat hgas] at ok
  exact ⟨_, ok, hcode, hj, hm, by simp [hpc], by simp [hst, hrd], hmem, rfl, hrun, herr, hout, hs,
    hss, hrd⟩

/-- From Byzantium, RETURNDATASIZE pushes the size of the return data, for 2 gas, by EIP-211.

The frame keeps its return data.

The word is the size modulo `2 ^ 256`.

It holds over the steps from frames that are monotone in gas. -/
theorem returndatasizeG (hfork : .byzantium ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x3d) (hgas : 2 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 returnData.size :: stack) memory (gas - 2)
        state substate returnData) :=
  (returndatasizeGA hfork hlt hbyte hgas hstack).toG

/-- From Byzantium, RETURNDATASIZE pushes the size of the return data, for 2 gas, by EIP-211.

The frame keeps its return data.

The word is the size modulo `2 ^ 256`. -/
theorem returndatasize (hfork : .byzantium ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x3d) (hgas : 2 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 returnData.size :: stack) memory (gas - 2)
        state substate returnData) :=
  (returndatasizeG hfork hlt hbyte hgas hstack).toHoare

/-- A two-operand instruction of the stack, on `x` then `y`, puts `f x y` in their place.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem binaryGA {byte : UInt8} {op : Op} {cost : Nat} {f : U256 → U256 → U256} {x y : U256}
    {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction (Meter := Nat) fork op = some (binaryOp cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true) (hgas : cost ≤ gas) :
    HoareGA fork (At code message pc (x :: y :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (f x y :: rest) memory (gas - cost) state substate returnData) := by
  apply At.ruleGA hlt hbyte decoded hrun admitted (runMono_binaryOp cost f)
    (noAbort_binaryOp cost f)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [binaryOp_cons hst, charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, hmem, by simp [hg], hrun, herr, hout, hs, hss,
    hrd⟩

/-- A two-operand instruction of the stack, on `x` then `y`, puts `f x y` in their place.

It holds over the steps from frames that are monotone in gas. -/
theorem binaryG {byte : UInt8} {op : Op} {cost : Nat} {f : U256 → U256 → U256} {x y : U256}
    {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction (Meter := Nat) fork op = some (binaryOp cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true) (hgas : cost ≤ gas) :
    HoareG fork (At code message pc (x :: y :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (f x y :: rest) memory (gas - cost) state substate returnData) :=
  (binaryGA hlt hbyte decoded hrun admitted hgas).toG

/-- A two-operand instruction of the stack, on `x` then `y`, puts `f x y` in their place. -/
theorem binary {byte : UInt8} {op : Op} {cost : Nat} {f : U256 → U256 → U256} {x y : U256}
    {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction (Meter := Nat) fork op = some (binaryOp cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true) (hgas : cost ≤ gas) :
    Hoare fork (At code message pc (x :: y :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (f x y :: rest) memory (gas - cost) state substate returnData) :=
  (binaryG hlt hbyte decoded hrun admitted hgas).toHoare

/-- A one-operand instruction of the stack, on `x`, puts `f x` in its place.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem unaryGA {byte : UInt8} {op : Op} {cost : Nat} {f : U256 → U256} {x : U256}
    {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction (Meter := Nat) fork op = some (unaryOp cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true) (hgas : cost ≤ gas) :
    HoareGA fork (At code message pc (x :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (f x :: rest) memory (gas - cost) state substate returnData) := by
  apply At.ruleGA hlt hbyte decoded hrun admitted (runMono_unaryOp cost f) (noAbort_unaryOp cost f)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [unaryOp_cons hst, charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, hmem, by simp [hg], hrun, herr, hout, hs, hss,
    hrd⟩

/-- A one-operand instruction of the stack, on `x`, puts `f x` in its place.

It holds over the steps from frames that are monotone in gas. -/
theorem unaryG {byte : UInt8} {op : Op} {cost : Nat} {f : U256 → U256} {x : U256}
    {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction (Meter := Nat) fork op = some (unaryOp cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true) (hgas : cost ≤ gas) :
    HoareG fork (At code message pc (x :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (f x :: rest) memory (gas - cost) state substate returnData) :=
  (unaryGA hlt hbyte decoded hrun admitted hgas).toG

/-- A one-operand instruction of the stack, on `x`, puts `f x` in its place. -/
theorem unary {byte : UInt8} {op : Op} {cost : Nat} {f : U256 → U256} {x : U256}
    {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction (Meter := Nat) fork op = some (unaryOp cost f))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true) (hgas : cost ≤ gas) :
    Hoare fork (At code message pc (x :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (f x :: rest) memory (gas - cost) state substate returnData) :=
  (unaryG hlt hbyte decoded hrun admitted hgas).toHoare

/-- JUMP to a JUMPDEST of the code goes there, for 8 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem jumpGA {destination : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x56) (hgas : 8 ≤ gas)
    (valid : isValidJumpDest (validJumpDestinations code) destination.toNat = true) :
    HoareGA fork (At code message pc (destination :: rest) memory gas state substate returnData)
      (At code message destination.toNat rest memory (gas - 8) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .jump) rfl (Fork.frontier_le _))
    instruction_jump (fun _ => rfl) runMono_jump noAbort_jump
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [jumpStep_of_isValidJumpDest hst (charge_nat (by rw [hg]; exact hgas))
    (by rw [hj]; exact valid)]
  exact ⟨_, rfl, hcode, hj, hm, rfl, rfl, hmem, by simp [hg, OPCODE_JUMP, MID], hrun, herr, hout,
    hs, hss, hrd⟩

/-- JUMP to a JUMPDEST of the code goes there, for 8 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem jumpG {destination : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x56) (hgas : 8 ≤ gas)
    (valid : isValidJumpDest (validJumpDestinations code) destination.toNat = true) :
    HoareG fork (At code message pc (destination :: rest) memory gas state substate returnData)
      (At code message destination.toNat rest memory (gas - 8) state substate returnData) :=
  (jumpGA hlt hbyte hgas valid).toG

/-- JUMP to a JUMPDEST of the code goes there, for 8 gas. -/
theorem jump {destination : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x56) (hgas : 8 ≤ gas)
    (valid : isValidJumpDest (validJumpDestinations code) destination.toNat = true) :
    Hoare fork (At code message pc (destination :: rest) memory gas state substate returnData)
      (At code message destination.toNat rest memory (gas - 8) state substate returnData) :=
  (jumpG hlt hbyte hgas valid).toHoare

/-- MLOAD puts the word of memory at an offset in its place, after memory grows to hold it. -/
theorem mloadGA {start : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x51`, the opcode MLOAD.
    (hbyte : code[pc] = 0x51)
    -- The frame holds 3 gas and the price of the growth of memory to cover the word.
    (hgas : 3 + (extendMemory memory.size [(start, 32)]).cost ≤ gas) :
    -- From the running frame with the offset on top of the stack, the steps reach a frame.
    HoareGA fork (At code message pc (start :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The offset is replaced by the word of the grown memory at that offset.
        (loadWord (memoryReadBytes
          -- Memory grows to cover the word.
          (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat 32) 0 32 :: rest)
        (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
        -- The frame pays 3 and the growth of memory.
        (gas - (3 + (extendMemory memory.size [(start, 32)]).cost)) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .mload) rfl (Fork.frontier_le _))
    instruction_mload (fun _ => rfl) runMono_mload noAbort_mload
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hmem hg
  have hcost : OPCODE_MLOAD_BASE = 3 := rfl
  rw [mloadStep_cons hst]
  dsimp only
  rw [hcost, charge_nat hgas]
  refine ⟨_, rfl, hcode, hj, hm, by simp [hpc], ?_, ?_, ?_, hrun, herr, hout, hs, hss, hrd⟩
  · show _ :: rest = _ :: rest
    rfl
  · simp
  · simp

/-- MLOAD puts the word of memory at an offset in its place, after memory grows to hold it. -/
theorem mloadG {start : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x51`, the opcode MLOAD.
    (hbyte : code[pc] = 0x51)
    -- The frame holds 3 gas and the price of the growth of memory to cover the word.
    (hgas : 3 + (extendMemory memory.size [(start, 32)]).cost ≤ gas) :
    -- The triple is over the steps from frames that are monotone in gas.
    HoareG fork
      -- From the running frame with the offset on top of the stack, the steps reach a frame.
      (At code message pc (start :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The offset is replaced by the word of the grown memory at that offset.
        (loadWord (memoryReadBytes
          (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat 32) 0 32 :: rest)
        -- Memory grows to cover the word.
        (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
        -- The frame pays 3 and the growth of memory.
        (gas - (3 + (extendMemory memory.size [(start, 32)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (mloadGA hlt hbyte hgas).toG

/-- MLOAD puts the word of memory at an offset in its place, after memory grows to hold it. -/
theorem mload {start : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x51`, the opcode MLOAD.
    (hbyte : code[pc] = 0x51)
    -- The frame holds 3 gas and the price of the growth of memory to cover the word.
    (hgas : 3 + (extendMemory memory.size [(start, 32)]).cost ≤ gas) :
    -- From the running frame with the offset on top of the stack, the steps reach a frame.
    Hoare fork (At code message pc (start :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The offset is replaced by the word of the grown memory at that offset.
        (loadWord (memoryReadBytes
          (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat 32) 0 32 :: rest)
        -- Memory grows to cover the word.
        (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
        -- The frame pays 3 and the growth of memory.
        (gas - (3 + (extendMemory memory.size [(start, 32)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (mloadG hlt hbyte hgas).toHoare

/-- The byte `0x80 + n` decodes as DUP(n + 1). -/
theorem decode_dup (n : Fin 16) : Op.decode (0x80 + n.val).toUInt8 = some (.dup n) := by
  revert n
  decide

/-- DUP(n + 1), for the `n` that the byte at the program counter decodes to.

It pushes a copy of the word `x` at depth `n`, for 3 gas, with room for a word.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem dup_of_decodeGA {byte : UInt8} {n : Fin 16} {x : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.dup n))
    (hx : stack[n.val]? = some x) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (x :: stack) memory (gas - 3) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode decoded (Fork.frontier_le _)) (instruction_dup n)
    (fun _ => rfl) (runMono_dupN n) (noAbort_dupN n)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  have hlen : evm.stack.val.length < STACK_LIMIT := by rw [hst]; exact hstack
  rw [dupN_of_getElem? (x := x) (by rw [hst]; exact hx) hlen,
    charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], by simp [hst], hmem,
    by simp [hg, OPCODE_DUP, VERY_LOW], hrun, herr, hout, hs, hss, hrd⟩

/-- DUP(n + 1), for the `n` that the byte at the program counter decodes to.

It pushes a copy of the word `x` at depth `n`, for 3 gas, with room for a word.

It holds over the steps from frames that are monotone in gas. -/
theorem dup_of_decodeG {byte : UInt8} {n : Fin 16} {x : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.dup n))
    (hx : stack[n.val]? = some x) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (x :: stack) memory (gas - 3) state substate returnData) :=
  (dup_of_decodeGA hlt hbyte decoded hx hgas hstack).toG

/-- DUP(n + 1), for the `n` that the byte at the program counter decodes to.

It pushes a copy of the word `x` at depth `n`, for 3 gas, with room for a word. -/
theorem dup_of_decode {byte : UInt8} {n : Fin 16} {x : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.dup n))
    (hx : stack[n.val]? = some x) (hgas : 3 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (x :: stack) memory (gas - 3) state substate returnData) :=
  (dup_of_decodeG hlt hbyte decoded hx hgas hstack).toHoare

/-- DUP(n + 1) pushes a copy of the word `x` at depth `n`, for 3 gas, with room for a word.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem dupGA (n : Fin 16) {x : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = (0x80 + n.val).toUInt8) (hx : stack[n.val]? = some x) (hgas : 3 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (x :: stack) memory (gas - 3) state substate returnData) :=
  dup_of_decodeGA hlt hbyte (decode_dup n) hx hgas hstack

/-- DUP(n + 1) pushes a copy of the word `x` at depth `n`, for 3 gas, with room for a word.

It holds over the steps from frames that are monotone in gas. -/
theorem dupG (n : Fin 16) {x : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = (0x80 + n.val).toUInt8) (hx : stack[n.val]? = some x) (hgas : 3 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (x :: stack) memory (gas - 3) state substate returnData) :=
  (dupGA n hlt hbyte hx hgas hstack).toG

/-- DUP(n + 1) pushes a copy of the word `x` at depth `n`, for 3 gas, with room for a word. -/
theorem dup (n : Fin 16) {x : U256} (hlt : pc < code.size)
    (hbyte : code[pc] = (0x80 + n.val).toUInt8) (hx : stack[n.val]? = some x) (hgas : 3 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (x :: stack) memory (gas - 3) state substate returnData) :=
  (dupG n hlt hbyte hx hgas hstack).toHoare

/-- DUP1 pushes a copy of the top word, for 3 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem dup1GA {x : U256} {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = 0x80)
    (hgas : 3 ≤ gas) (hstack : (x :: rest).length < STACK_LIMIT) :
    HoareGA fork (At code message pc (x :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (x :: x :: rest) memory (gas - 3) state substate returnData) :=
  dupGA 0 hlt (by rw [hbyte]; rfl) rfl hgas hstack

/-- DUP1 pushes a copy of the top word, for 3 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem dup1G {x : U256} {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = 0x80)
    (hgas : 3 ≤ gas) (hstack : (x :: rest).length < STACK_LIMIT) :
    HoareG fork (At code message pc (x :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (x :: x :: rest) memory (gas - 3) state substate returnData) :=
  (dup1GA hlt hbyte hgas hstack).toG

/-- DUP1 pushes a copy of the top word, for 3 gas. -/
theorem dup1 {x : U256} {rest : List U256} (hlt : pc < code.size) (hbyte : code[pc] = 0x80)
    (hgas : 3 ≤ gas) (hstack : (x :: rest).length < STACK_LIMIT) :
    Hoare fork (At code message pc (x :: rest) memory gas state substate returnData)
      (At code message (pc + 1) (x :: x :: rest) memory (gas - 3) state substate returnData) :=
  (dup1G hlt hbyte hgas hstack).toHoare

/-- JUMPDEST costs 1 and goes on.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem jumpdestGA (hlt : pc < code.size) (hbyte : code[pc] = 0x5b) (hgas : 1 ≤ gas) :
    HoareGA fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) stack memory (gas - 1) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .jumpdest) rfl (Fork.frontier_le _))
    instruction_jumpdest (fun _ => rfl) runMono_jumpdest noAbort_jumpdest
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [jumpdestStep_eq, charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], hst, hmem, by simp [hg, OPCODE_JUMPDEST], hrun,
    herr, hout, hs, hss, hrd⟩

/-- JUMPDEST costs 1 and goes on.

It holds over the steps from frames that are monotone in gas. -/
theorem jumpdestG (hlt : pc < code.size) (hbyte : code[pc] = 0x5b) (hgas : 1 ≤ gas) :
    HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) stack memory (gas - 1) state substate returnData) :=
  (jumpdestGA hlt hbyte hgas).toG

/-- JUMPDEST costs 1 and goes on. -/
theorem jumpdest (hlt : pc < code.size) (hbyte : code[pc] = 0x5b) (hgas : 1 ≤ gas) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) stack memory (gas - 1) state substate returnData) :=
  (jumpdestG hlt hbyte hgas).toHoare

/-- JUMPI on the condition 0 goes on to the next opcode, for 10 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem jumpi_zeroGA {destination : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) :
    HoareGA fork
      (At code message pc (destination :: 0 :: rest) memory gas state substate returnData)
      (At code message (pc + 1) rest memory (gas - 10) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .jumpi) rfl (Fork.frontier_le _))
    instruction_jumpi (fun _ => rfl) runMono_jumpi noAbort_jumpi
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [jumpiStep_zero hst, charge_nat (by rw [hg]; exact hgas)]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, hmem, by simp [hg, OPCODE_JUMPI, HIGH],
    hrun, herr, hout, hs, hss, hrd⟩

/-- JUMPI on the condition 0 goes on to the next opcode, for 10 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem jumpi_zeroG {destination : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) :
    HoareG fork (At code message pc (destination :: 0 :: rest) memory gas state substate returnData)
      (At code message (pc + 1) rest memory (gas - 10) state substate returnData) :=
  (jumpi_zeroGA hlt hbyte hgas).toG

/-- JUMPI on the condition 0 goes on to the next opcode, for 10 gas. -/
theorem jumpi_zero {destination : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) :
    Hoare fork (At code message pc (destination :: 0 :: rest) memory gas state substate returnData)
      (At code message (pc + 1) rest memory (gas - 10) state substate returnData) :=
  (jumpi_zeroG hlt hbyte hgas).toHoare

/-- JUMPI on a condition equal to 0 goes to the next opcode, for 10 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem jumpi_of_eq_zeroGA {destination condition : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) (zero : condition = 0) :
    HoareGA fork
      (At code message pc (destination :: condition :: rest) memory gas state substate returnData)
      (At code message (pc + 1) rest memory (gas - 10) state substate returnData) := by
  subst zero
  exact jumpi_zeroGA hlt hbyte hgas

/-- JUMPI on a condition equal to 0 goes to the next opcode, for 10 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem jumpi_of_eq_zeroG {destination condition : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) (zero : condition = 0) :
    HoareG fork
      (At code message pc (destination :: condition :: rest) memory gas state substate returnData)
      (At code message (pc + 1) rest memory (gas - 10) state substate returnData) :=
  (jumpi_of_eq_zeroGA hlt hbyte hgas zero).toG

/-- JUMPI on a condition equal to 0 goes to the next opcode, for 10 gas. -/
theorem jumpi_of_eq_zero {destination condition : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) (zero : condition = 0) :
    Hoare fork
      (At code message pc (destination :: condition :: rest) memory gas state substate returnData)
      (At code message (pc + 1) rest memory (gas - 10) state substate returnData) :=
  (jumpi_of_eq_zeroG hlt hbyte hgas zero).toHoare

/-- JUMPI on a nonzero condition, to a JUMPDEST of the code, jumps there, for 10 gas.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem jumpi_takenGA {destination condition : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) (nonzero : condition ≠ 0)
    (valid : isValidJumpDest (validJumpDestinations code) destination.toNat = true) :
    HoareGA fork
      (At code message pc (destination :: condition :: rest) memory gas state substate returnData)
      (At code message destination.toNat rest memory (gas - 10) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .jumpi) rfl (Fork.frontier_le _))
    instruction_jumpi (fun _ => rfl) runMono_jumpi noAbort_jumpi
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [jumpiStep_of_isValidJumpDest hst nonzero (charge_nat (by rw [hg]; exact hgas))
    (by rw [hj]; exact valid)]
  exact ⟨_, rfl, hcode, hj, hm, rfl, rfl, hmem, by simp [hg, OPCODE_JUMPI, HIGH], hrun, herr,
    hout, hs, hss, hrd⟩

/-- JUMPI on a nonzero condition, to a JUMPDEST of the code, jumps there, for 10 gas.

It holds over the steps from frames that are monotone in gas. -/
theorem jumpi_takenG {destination condition : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) (nonzero : condition ≠ 0)
    (valid : isValidJumpDest (validJumpDestinations code) destination.toNat = true) :
    HoareG fork
      (At code message pc (destination :: condition :: rest) memory gas state substate returnData)
      (At code message destination.toNat rest memory (gas - 10) state substate returnData) :=
  (jumpi_takenGA hlt hbyte hgas nonzero valid).toG

/-- JUMPI on a nonzero condition, to a JUMPDEST of the code, jumps there, for 10 gas. -/
theorem jumpi_taken {destination condition : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x57) (hgas : 10 ≤ gas) (nonzero : condition ≠ 0)
    (valid : isValidJumpDest (validJumpDestinations code) destination.toNat = true) :
    Hoare fork
      (At code message pc (destination :: condition :: rest) memory gas state substate returnData)
      (At code message destination.toNat rest memory (gas - 10) state substate returnData) :=
  (jumpi_takenG hlt hbyte hgas nonzero valid).toHoare

/-- MSTORE writes a word at an offset of memory, after memory grows to hold it. -/
theorem mstoreGA {start value : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x52`, the opcode MSTORE.
    (hbyte : code[pc] = 0x52)
    -- The frame holds 3 gas and the price of the growth of memory to cover the word.
    (hgas : 3 + (extendMemory memory.size [(start, 32)]).cost ≤ gas) :
    -- From the running frame with the offset and the word on top, the steps reach a frame.
    HoareGA fork (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the offset and the word popped.
      (At code message (pc + 1) rest
        -- Memory grows to cover the word, then holds the 32 bytes of `value` at the offset.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat (wordBytes value))
        -- The frame pays 3 and the growth of memory.
        (gas - (3 + (extendMemory memory.size [(start, 32)]).cost)) state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .mstore) rfl (Fork.frontier_le _))
    instruction_mstore (fun _ => rfl) runMono_mstore noAbort_mstore
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hmem hg
  have hcost : OPCODE_MSTORE_BASE = 3 := rfl
  rw [mstoreStep_cons hst]
  dsimp only
  rw [hcost, charge_nat hgas]
  refine ⟨_, rfl, hcode, hj, hm, by simp [hpc], ?_, ?_, ?_, hrun, herr, hout, hs, hss, hrd⟩
  · show rest = rest
    rfl
  · simp
  · simp

/-- MSTORE writes a word at an offset of memory, after memory grows to hold it. -/
theorem mstoreG {start value : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x52`, the opcode MSTORE.
    (hbyte : code[pc] = 0x52)
    -- The frame holds 3 gas and the price of the growth of memory to cover the word.
    (hgas : 3 + (extendMemory memory.size [(start, 32)]).cost ≤ gas) :
    -- The triple is over the steps from frames that are monotone in gas.
    HoareG fork
      -- From the running frame with the offset and the word on top, the steps reach a frame.
      (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the offset and the word popped.
      (At code message (pc + 1) rest
        -- Memory grows to cover the word, then holds the 32 bytes of `value` at the offset.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat (wordBytes value))
        -- The frame pays 3 and the growth of memory.
        (gas - (3 + (extendMemory memory.size [(start, 32)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (mstoreGA hlt hbyte hgas).toG

/-- MSTORE writes a word at an offset of memory, after memory grows to hold it. -/
theorem mstore {start value : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x52`, the opcode MSTORE.
    (hbyte : code[pc] = 0x52)
    -- The frame holds 3 gas and the price of the growth of memory to cover the word.
    (hgas : 3 + (extendMemory memory.size [(start, 32)]).cost ≤ gas) :
    -- From the running frame with the offset and the word on top, the steps reach a frame.
    Hoare fork (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the offset and the word popped.
      (At code message (pc + 1) rest
        -- Memory grows to cover the word, then holds the 32 bytes of `value` at the offset.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, 32)]).expandBy)
          start.toNat (wordBytes value))
        -- The frame pays 3 and the growth of memory.
        (gas - (3 + (extendMemory memory.size [(start, 32)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (mstoreG hlt hbyte hgas).toHoare

/-- KECCAK256 puts the hash of a range of memory in place of its start and its size. -/
theorem keccak256GA {start size : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x20`, the opcode KECCAK256.
    (hbyte : code[pc] = 0x20)
    -- The frame holds the price of the hash on `size` bytes and of the growth of memory.
    (hgas :
      keccak256Cost size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- From the running frame with the start and the size on top, the steps reach a frame.
    HoareGA fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The start and the size are replaced by the hash of the range of the grown memory.
        (keccak (memoryReadBytes
          -- Memory grows to cover the range.
          (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat) :: rest)
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        -- The frame pays the price of the hash and the growth of memory.
        (gas - (keccak256Cost size + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .keccak256) rfl (Fork.frontier_le _))
    instruction_keccak256 (fun _ => rfl) runMono_keccak256 noAbort_keccak256
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hmem hg
  rw [keccak256Step_cons hst]
  dsimp only
  rw [charge_nat hgas]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun, herr, hout, hs, hss, hrd⟩

/-- KECCAK256 puts the hash of a range of memory in place of its start and its size. -/
theorem keccak256G {start size : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x20`, the opcode KECCAK256.
    (hbyte : code[pc] = 0x20)
    -- The frame holds the price of the hash on `size` bytes and of the growth of memory.
    (hgas :
      keccak256Cost size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The triple is over the steps from frames that are monotone in gas.
    HoareG fork
      -- From the running frame with the start and the size on top, the steps reach a frame.
      (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The start and the size are replaced by the hash of the range of the grown memory.
        (keccak (memoryReadBytes
          (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat) :: rest)
        -- Memory grows to cover the range.
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        -- The frame pays the price of the hash and the growth of memory.
        (gas - (keccak256Cost size + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (keccak256GA hlt hbyte hgas).toG

/-- KECCAK256 puts the hash of a range of memory in place of its start and its size. -/
theorem keccak256 {start size : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x20`, the opcode KECCAK256.
    (hbyte : code[pc] = 0x20)
    -- The frame holds the price of the hash on `size` bytes and of the growth of memory.
    (hgas :
      keccak256Cost size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- From the running frame with the start and the size on top, the steps reach a frame.
    Hoare fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The start and the size are replaced by the hash of the range of the grown memory.
        (keccak (memoryReadBytes
          (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat) :: rest)
        -- Memory grows to cover the range.
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        -- The frame pays the price of the hash and the growth of memory.
        (gas - (keccak256Cost size + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (keccak256G hlt hbyte hgas).toHoare

/-- The price of SLOAD from Berlin: 2100 for a cold slot and 100 for a warm one, by EIP-2929. -/
theorem sloadCost_of_berlin (h : .berlin ≤ fork) (access : AccessKind) :
    sloadCost fork access = if access = .cold then 2100 else 100 := by
  cases access <;> simp [sloadCost, h, COLD_STORAGE_ACCESS, WARM_ACCESS]

/-- From Berlin, SLOAD puts the word of a slot of the current account in place of its key. -/
theorem sloadGA
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the key, the rest of the stack, and whether the slot is cold or warm.
    {key : U256} {rest : List U256} {access : AccessKind}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x54`, the opcode SLOAD.
    (hbyte : code[pc] = 0x54)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds 2100 gas for a cold slot, or 100 for a warm one.
    (hgas : (if access = .cold then 2100 else 100) ≤ gas)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From the running frame with the key on top of the stack, the steps reach a frame.
    HoareGA fork (At code message pc (key :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The key is replaced by the word of the slot of the current account, and memory stays.
        (state.getStorage message.currentTarget (U256.toBeBytes key) :: rest) memory
        -- The frame pays 2100 for a cold slot, or 100 for a warm one.
        (gas - if access = .cold then 2100 else 100)
        -- The state records the read of the slot.
        (state.recordStorageRead message.currentTarget (U256.toBeBytes key))
        -- The slot joins the accessed keys of the current account, and the return data stays.
        { substate with
          accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key))) } returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .sload) rfl (Fork.frontier_le _))
    instruction_sload (by simp [hpure]) runMono_sload noAbort_sload
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hm hg hs hss
  rw [sloadStep_cons hst]
  simp only [accessStorageKey, hfork, ↓reduceIte, haccess, sloadCost_of_berlin hfork]
  rw [charge_nat hgas]
  refine ⟨_, rfl, hcode, hj, rfl, by simp [hpc], ?_, hmem, ?_, hrun, herr, hout, rfl, rfl, hrd⟩
  · show _ :: rest = _ :: rest
    rfl
  · simp

/-- From Berlin, SLOAD puts the word of a slot of the current account in place of its key. -/
theorem sloadG
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the key, the rest of the stack, and whether the slot is cold or warm.
    {key : U256} {rest : List U256} {access : AccessKind}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x54`, the opcode SLOAD.
    (hbyte : code[pc] = 0x54)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds 2100 gas for a cold slot, or 100 for a warm one.
    (hgas : (if access = .cold then 2100 else 100) ≤ gas)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From the running frame with the key on top of the stack, the steps reach a frame.
    HoareG fork (At code message pc (key :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The key is replaced by the word of the slot of the current account, and memory stays.
        (state.getStorage message.currentTarget (U256.toBeBytes key) :: rest) memory
        -- The frame pays 2100 for a cold slot, or 100 for a warm one.
        (gas - if access = .cold then 2100 else 100)
        -- The state records the read of the slot.
        (state.recordStorageRead message.currentTarget (U256.toBeBytes key))
        -- The slot joins the accessed keys of the current account, and the return data stays.
        { substate with
          accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key))) } returnData) :=
  (sloadGA hfork hlt hbyte haccess hgas hpure).toG

/-- From Berlin, SLOAD puts the word of a slot of the current account in place of its key. -/
theorem sload
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the key, the rest of the stack, and whether the slot is cold or warm.
    {key : U256} {rest : List U256} {access : AccessKind}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x54`, the opcode SLOAD.
    (hbyte : code[pc] = 0x54)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds 2100 gas for a cold slot, or 100 for a warm one.
    (hgas : (if access = .cold then 2100 else 100) ≤ gas)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From the running frame with the key on top of the stack, the steps reach a frame.
    Hoare fork (At code message pc (key :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction.
      (At code message (pc + 1)
        -- The key is replaced by the word of the slot of the current account, and memory stays.
        (state.getStorage message.currentTarget (U256.toBeBytes key) :: rest) memory
        -- The frame pays 2100 for a cold slot, or 100 for a warm one.
        (gas - if access = .cold then 2100 else 100)
        -- The state records the read of the slot.
        (state.recordStorageRead message.currentTarget (U256.toBeBytes key))
        -- The slot joins the accessed keys of the current account, and the return data stays.
        { substate with
          accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key))) } returnData) :=
  (sloadG hfork hlt hbyte haccess hgas hpure).toHoare

/-- What a stopped frame holds: whether it reverted, its output, its gas, state and substate. -/
def Halted (reverted : Bool) (output : ByteArray) (gas : Nat) (state : State.TransactionState)
    (substate : Substate) (evm : Evm fork Nat) : Prop :=
  evm.running = false ∧ evm.error = (if reverted then some .revert else none) ∧
    evm.output = output ∧ evm.gas = gas ∧ evm.state = state ∧ evm.substate = substate

/-- STOP stops the frame with no error and an empty output, at no price.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem stopGA (hlt : pc < code.size) (hbyte : code[pc] = 0x00) :
    SpecGA fork (At code message pc stack memory gas state substate returnData)
      (Halted false .empty gas state substate) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .stop) rfl (Fork.frontier_le _)) rfl
    (fun _ => rfl) runMono_stop noAbort_stop
  rintro evm ⟨-, -, -, -, -, -, hg, -, herr, hout, hs, hss, -⟩
  exact ⟨_, stopStep_eq evm, rfl, rfl, herr, hout, hg, hs, hss⟩

/-- STOP stops the frame with no error and an empty output, at no price.

It holds over the steps from frames that are monotone in gas. -/
theorem stopG (hlt : pc < code.size) (hbyte : code[pc] = 0x00) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (Halted false .empty gas state substate) :=
  (stopGA hlt hbyte).toG

/-- STOP stops the frame with no error and an empty output, at no price. -/
theorem stop (hlt : pc < code.size) (hbyte : code[pc] = 0x00) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (Halted false .empty gas state substate) :=
  (stopG hlt hbyte).toSpec

/-- A frame at or past the end of its code stops as STOP does, at no price.

It holds over the steps from frames that are monotone in gas. -/
theorem stop_of_size_leG (hle : code.size ≤ pc) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (Halted false .empty gas state substate) := by
  apply Triple.of_step
  rintro evm ⟨hcode, -, -, hpc, -, -, hg, hrun, herr, hout, hs, hss, -⟩
  have past : evm.code.size ≤ evm.pc := by rw [hcode, hpc]; exact hle
  refine ⟨_, ⟨.next hrun (step_of_size_le past), ?_⟩, rfl, rfl, herr, hout, hg, hs, hss⟩
  -- With less gas the frame is still past the end of its code, and stops the same way.
  rintro k low rfl
  exact .inr ⟨_, step_of_size_le past, step_of_size_le past⟩

/-- A frame at or past the end of its code stops as STOP does, at no price. -/
theorem stop_of_size_le (hle : code.size ≤ pc) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (Halted false .empty gas state substate) :=
  (stop_of_size_leG hle).toSpec

/-- RETURN stops the frame with a range of memory as its output, and pays the growth of memory.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem returnGA {start size : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0xf3) (hgas : (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    SpecGA fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      (Halted false
        (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat)
        (gas - (extendMemory memory.size [(start, size)]).cost) state substate) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .«return») rfl (Fork.frontier_le _))
    instruction_return (fun _ => rfl) runMono_return noAbort_return
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, -⟩
  subst hmem hg
  rw [returnStep_cons hst]
  dsimp only
  rw [charge_nat hgas]
  exact ⟨_, rfl, rfl, rfl, herr, rfl, by simp, hs, hss⟩

/-- RETURN stops the frame with a range of memory as its output, and pays the growth of memory.

It holds over the steps from frames that are monotone in gas. -/
theorem returnG {start size : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0xf3) (hgas : (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    SpecG fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      (Halted false
        (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat)
        (gas - (extendMemory memory.size [(start, size)]).cost) state substate) :=
  (returnGA hlt hbyte hgas).toG

/-- RETURN stops the frame with a range of memory as its output, and pays the growth of memory. -/
theorem «return» {start size : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0xf3) (hgas : (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    Spec fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      (Halted false
        (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat)
        (gas - (extendMemory memory.size [(start, size)]).cost) state substate) :=
  (returnG hlt hbyte hgas).toSpec

/-- From Byzantium, REVERT stops the frame with the revert error and a range of memory as output. -/
theorem revertGA
    -- The fork is Byzantium or later.
    (hfork : .byzantium ≤ fork)
    -- Take the start and the size of the range, and the rest of the stack.
    {start size : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0xfd`, the opcode REVERT.
    (hbyte : code[pc] = 0xfd)
    -- The frame holds the price of the growth of memory to cover the range.
    (hgas : (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- From the running frame with the start and the size on top, the steps reach a stopped frame.
    SpecGA fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- That frame stopped with the revert error.
      (Halted true
        -- Its output is the range of the grown memory.
        (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat)
        -- Its gas is what is left after it pays the growth of memory.
        (gas - (extendMemory memory.size [(start, size)]).cost) state substate) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode (op := .revert) rfl hfork)
    (instruction_revert hfork) (fun _ => rfl) runMono_revert noAbort_revert
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, -⟩
  subst hmem hg
  rw [revertStep_eq, returnStep_cons hst]
  dsimp only
  rw [charge_nat hgas]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, by simp, hs, hss⟩

/-- From Byzantium, REVERT stops the frame with the revert error and a range of memory as output. -/
theorem revertG
    -- The fork is Byzantium or later.
    (hfork : .byzantium ≤ fork)
    -- Take the start and the size of the range, and the rest of the stack.
    {start size : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0xfd`, the opcode REVERT.
    (hbyte : code[pc] = 0xfd)
    -- The frame holds the price of the growth of memory to cover the range.
    (hgas : (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The specification is over the steps from frames that are monotone in gas.
    SpecG fork
      -- From the running frame with the start and the size on top, the steps reach a stopped frame.
      (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- That frame stopped with the revert error.
      (Halted true
        -- Its output is the range of the grown memory.
        (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat)
        -- Its gas is what is left after it pays the growth of memory.
        (gas - (extendMemory memory.size [(start, size)]).cost)
        -- The state and the substate stay.
        state substate) :=
  (revertGA hfork hlt hbyte hgas).toG

/-- From Byzantium, REVERT stops the frame with the revert error and a range of memory as output. -/
theorem revert
    -- The fork is Byzantium or later.
    (hfork : .byzantium ≤ fork)
    -- Take the start and the size of the range, and the rest of the stack.
    {start size : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0xfd`, the opcode REVERT.
    (hbyte : code[pc] = 0xfd)
    -- The frame holds the price of the growth of memory to cover the range.
    (hgas : (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- From the running frame with the start and the size on top, the steps reach a stopped frame.
    Spec fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- That frame stopped with the revert error.
      (Halted true
        -- Its output is the range of the grown memory.
        (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat size.toNat)
        -- Its gas is what is left after it pays the growth of memory.
        (gas - (extendMemory memory.size [(start, size)]).cost)
        -- The state and the substate stay.
        state substate) :=
  (revertG hfork hlt hbyte hgas).toSpec

/-! ## SSTORE

From Berlin, its price and its refund are those of EIP-2200, with the prices of EIP-2929.

From Glamsterdam, they are those of EIP-8038.

It may abort, so its rule is first proved over the steps from frames that are monotone in gas.
-/

/-- SSTORE runs the write of a word of storage. -/
theorem instruction_sstore : instruction (Meter := Nat) fork .sstore = some sstoreStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- A refill of no state gas for a slot leaves a frame with one counter of gas as it is. -/
theorem refillSlotStateGas_zero (evm : Evm fork Nat) (address : Address) (key : Bytes32) :
    refillSlotStateGas evm address key 0 = evm := by
  unfold refillSlotStateGas
  split
  · rfl
  · rfl

/-- A charge of no state gas for a slot records nothing of the frame. -/
theorem chargeSlotStateGas_zero (evm : Evm fork Nat) (address : Address) (key : Bytes32) :
    chargeSlotStateGas evm address key 0 = chargeStateGas evm 0 := by
  unfold chargeSlotStateGas
  cases chargeStateGas evm 0 with
  | error e => rfl
  | ok mid =>
    show (match mid.message.txEnv.frame with
      | some view => if 0 = 0 then pure mid else _
      | none => pure mid) = Except.ok mid
    split <;> rfl

/-- The step of SSTORE from Berlin, with one counter of gas. -/
theorem sstoreStep_eq
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the frame, the key, the new word, the rest of the stack and the state after the write.
    {evm : Evm fork Nat} {key new : U256} {rest : List U256} {state' : State.TransactionState}
    -- The stack holds the key and the new word on top.
    (hst : evm.stack.val = key :: new :: rest)
    -- The frame is not static, so it may change the state.
    (hstatic : evm.message.isStatic = false)
    -- From Glamsterdam, a frame transaction records the frame of each slot charge, by EIP-8141.
    (plain : fork < .glamsterdam ∨ evm.message.txEnv.frame = none)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < evm.gas)
    -- The frame holds the execution gas and the state gas of the write.
    (hgas : sstoreTotalCost fork
      (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
      (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
      (AccessKind.of (U256.toBeBytes key)
        (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) ≤ evm.gas)
    -- The write of the new word, after the read of the slot is recorded, gives the state `state'`.
    (hset : (evm.state.recordStorageRead evm.message.currentTarget (U256.toBeBytes key)).setStorage
      evm.message.currentTarget (U256.toBeBytes key) new = .ok state') :
    -- The step succeeds with a frame `after`.
    ∃ after, sstoreStep evm = .ok after ∧
      -- The code and its jump destinations stay.
      after.code = evm.code ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
      -- The message stays.
      after.message = evm.message ∧
      -- The counter moves to the next instruction.
      after.pc = evm.pc + 1 ∧
      -- The key and the new word are popped.
      after.stack.val = rest ∧
      -- Memory stays.
      after.memory = evm.memory ∧
      -- The frame pays execution gas, of EIP-8038 from Glamsterdam, and the state gas of EIP-8037.
      after.gas = evm.gas - sstoreTotalCost fork
        -- The price comes from the original, current and new words, and from the access kind.
        (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
        (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
        (AccessKind.of (U256.toBeBytes key)
          (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) ∧
      -- The frame keeps its running flag and its error.
      after.running = evm.running ∧ after.error = evm.error ∧
      -- The frame keeps its output.
      after.output = evm.output ∧
      -- The state is `state'`, the result of the write.
      after.state = state' ∧
      -- The slot joins the accessed keys of the current account.
      after.substate = { evm.substate with
        accessedStorageKeys := evm.substate.accessedStorageKeys.insert evm.message.currentTarget
          ((evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅).insert
            (U256.toBeBytes key))
        -- It adds the refund of the write, which EIP-3529 and then EIP-8038 change.
        refundCounter := evm.substate.refundCounter + sstoreRefund fork
          (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
          (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new } ∧
      -- The frame keeps its return data.
      after.returnData = evm.returnData := by
  -- From Glamsterdam, the counter ignores the refill of state gas.
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst hstatic plain hstipend hgas hset ⊢
  subst hst
  let original := state.getStorageOriginal message.currentTarget (U256.toBeBytes key)
  let current := state.getStorage message.currentTarget (U256.toBeBytes key)
  let access := AccessKind.of (U256.toBeBytes key)
    (substate.accessedStorageKeys.getD message.currentTarget ∅)
  have hgas' : sstoreCost fork original current new access +
      sstoreStateGas fork original current new ≤ gas := by
    simpa [sstoreTotalCost, original, current, access] using hgas
  have he : sstoreCost fork original current new access ≤ gas := by omega
  have hs : sstoreStateGas fork original current new ≤
      gas - sstoreCost fork original current new access := by omega
  dsimp only [original, current, access] at he hs
  rcases plain with hglam | plain
  · -- Before Glamsterdam, the refill and the charge of state gas are 0.
    have hg : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
    have h0 : sstoreStateGas fork
        (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
        (state.getStorage message.currentTarget (U256.toBeBytes key)) new = 0 := by
      simp [sstoreStateGas_eq, hg]
    have h1 : sstoreStateRefill fork
        (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
        (state.getStorage message.currentTarget (U256.toBeBytes key)) new = 0 := by
      simp [sstoreStateRefill_eq, hg]
    simp [sstoreStep, popWord, Stack.pop, bind, Except.bind, pure, Except.pure, hist,
      GasMeter.gasLeft, Nat.not_le.mpr hstipend, accessStorageKey, hfork, recordStorageRead,
      keepReads, h0, h1, refillSlotStateGas_zero, chargeSlotStateGas_zero,
      chargeGas, GasMeter.charge, Nat.not_lt.mpr he, chargeStateGas, GasMeter.chargeState,
      hstatic, hset, Except.mapError, advance, sstoreTotalCost]
  · simp [sstoreStep, popWord, Stack.pop, bind, Except.bind, pure, Except.pure, hist,
      GasMeter.gasLeft, Nat.not_le.mpr hstipend, accessStorageKey, hfork, recordStorageRead,
      keepReads, refillSlotStateGas, chargeSlotStateGas, plain, refillStateGas, GasMeter.refill,
      chargeGas, GasMeter.charge, Nat.not_lt.mpr he, chargeStateGas, GasMeter.chargeState,
      Nat.not_lt.mpr hs, hstatic, hset,
      Except.mapError, advance, sstoreTotalCost, Nat.sub_sub]

/-- The step of SSTORE from Berlin, with one counter of gas, in any transaction.

It is the step outside a frame transaction, but leaves open the record of the frame transaction.

That record keeps the payer and the approval of the sender.

In a frame transaction, the charge and refill of a slot record their frame, by EIP-8141. -/
theorem sstoreStep_eq_frame (hfork : .berlin ≤ fork)
    {evm : Evm fork Nat} {key new : U256} {rest : List U256} {state' : State.TransactionState}
    (hst : evm.stack.val = key :: new :: rest) (hstatic : evm.message.isStatic = false)
    (hstipend : CALL_STIPEND < evm.gas)
    (hgas : sstoreTotalCost fork
      (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
      (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
      (AccessKind.of (U256.toBeBytes key)
        (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) ≤ evm.gas)
    (hset : (evm.state.recordStorageRead evm.message.currentTarget (U256.toBeBytes key)).setStorage
      evm.message.currentTarget (U256.toBeBytes key) new = .ok state') :
    ∃ after frame, sstoreStep evm = .ok after ∧
      -- The record keeps the payer and the approval of the sender.
      frame.payer = evm.substate.frame.payer ∧
      frame.senderApproved = evm.substate.frame.senderApproved ∧
      after.code = evm.code ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧ after.pc = evm.pc + 1 ∧ after.stack.val = rest ∧
      after.memory = evm.memory ∧
      after.gas = evm.gas - sstoreTotalCost fork
        (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
        (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
        (AccessKind.of (U256.toBeBytes key)
          (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)) ∧
      after.running = evm.running ∧ after.error = evm.error ∧ after.output = evm.output ∧
      after.state = state' ∧ after.substate = { evm.substate with
        accessedStorageKeys := evm.substate.accessedStorageKeys.insert evm.message.currentTarget
          ((evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅).insert
            (U256.toBeBytes key))
        refundCounter := evm.substate.refundCounter + sstoreRefund fork
          (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
          (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
        frame } ∧
      after.returnData = evm.returnData := by
  cases hframe : evm.message.txEnv.frame with
  | none =>
    obtain ⟨after, h, rest⟩ := sstoreStep_eq hfork hst hstatic (.inr hframe) hstipend hgas hset
    exact ⟨after, evm.substate.frame, h, rfl, rfl, rest⟩
  | some view =>
    have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
    rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
      state, substate, error⟩
    simp only at hst hstatic hframe hstipend hgas hset ⊢
    subst hst
    let original := state.getStorageOriginal message.currentTarget (U256.toBeBytes key)
    let current := state.getStorage message.currentTarget (U256.toBeBytes key)
    let access := AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅)
    have hgas' : sstoreCost fork original current new access +
        sstoreStateGas fork original current new ≤ gas := by
      simpa [sstoreTotalCost, original, current, access] using hgas
    have he : sstoreCost fork original current new access ≤ gas := by omega
    have hs : sstoreStateGas fork original current new ≤
        gas - sstoreCost fork original current new access := by omega
    dsimp only [original, current, access] at he hs
    simp [sstoreStep, popWord, Stack.pop, bind, Except.bind, pure, Except.pure, hist,
      GasMeter.gasLeft, Nat.not_le.mpr hstipend, accessStorageKey, hfork, recordStorageRead,
      keepReads, refillSlotStateGas, chargeSlotStateGas, hframe, refillStateGas, GasMeter.refill,
      chargeGas, GasMeter.charge, chargeStateGas, GasMeter.chargeState, hstatic,
      Except.mapError, advance, sstoreTotalCost]
    obtain ⟨payer, approved, -⟩ := substate.frame.refillSlot_facts message.currentTarget
      key.toBeBytes view.index (sstoreStateRefill fork
        (state.getStorageOriginal message.currentTarget key.toBeBytes)
        (state.getStorage message.currentTarget key.toBeBytes) new)
    by_cases hz : sstoreStateGas fork
        (state.getStorageOriginal message.currentTarget key.toBeBytes)
        (state.getStorage message.currentTarget key.toBeBytes) new = 0 <;>
      simp [hz, hframe, Nat.not_lt.mpr he, Nat.not_lt.mpr hs, hstatic, hset, Nat.sub_sub,
        FrameTxState.setOwner] <;>
      exact ⟨payer, approved⟩

/-- From Berlin, with one counter of gas, SSTORE writes a word to a slot of the current account.

It holds over the steps from frames that are monotone in gas.

From Glamsterdam, a frame transaction falls outside this exact substate.

There a slot charge of state gas records the frame of the slot, by EIP-8141. -/
theorem sstoreG (hfork : .berlin ≤ fork) {key new : U256}
    {rest : List U256} {access : AccessKind} {state' : State.TransactionState}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x55`, the opcode SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- From Glamsterdam, a frame transaction records the frame of each slot charge, by EIP-8141.
    (plain : fork < .glamsterdam ∨ message.txEnv.frame = none)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < gas)
    -- The frame pays execution gas and state gas.
    --
    -- Before Glamsterdam, the state gas is zero.
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    -- The write needs the account of the current address, and gives the state `state'`.
    (hset : (state.recordStorageRead message.currentTarget (U256.toBeBytes key)).setStorage
      message.currentTarget (U256.toBeBytes key) new = .ok state') :
    -- The triple is over the steps from frames that are monotone in gas.
    HoareG fork
      -- From the running frame with the key and the new word on top, the steps reach a frame.
      (At code message pc (key :: new :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the key and the new word popped.
      (At code message (pc + 1) rest memory
        (gas - sstoreTotalCost fork
          (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
          (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
        state'
        { substate with
          accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key))
          -- It adds the refund of the write.
          refundCounter := substate.refundCounter + sstoreRefund fork
            (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
            (state.getStorage message.currentTarget (U256.toBeBytes key)) new } returnData) := by
  apply At.ruleG hlt hbyte (ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
    instruction_sstore (fun _ => rfl) runMono_sstore
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hm hg hs hss haccess
  obtain ⟨after, h, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
    sstoreStep_eq hfork hst hstatic plain hstipend hgas hset
  exact ⟨after, h, by rw [a1, hcode], by rw [a2, hj], a3, by rw [a4, hpc], a5, by rw [a6, hmem],
    a7, by rw [a8, hrun], by rw [a9, herr], by rw [ao, hout], a10, a11, by rw [a12, hrd]⟩

/-- From Berlin, with one counter of gas, SSTORE writes a word to a slot of the current account.

This holds in any transaction, and leaves open the record of the frame transaction.

That record keeps the payer and the approval of the sender.

It holds over the steps from frames that are monotone in gas. -/
theorem sstoreG_frame (hfork : .berlin ≤ fork) {key new : U256}
    {rest : List U256} {access : AccessKind} {state' : State.TransactionState}
    -- The frame is not static, so it may change the state.
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < gas)
    -- The frame pays execution gas and state gas.
    --
    -- Before Glamsterdam, the state gas is zero.
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    -- The write needs the account of the current address, and gives the state `state'`.
    (hset : (state.recordStorageRead message.currentTarget (U256.toBeBytes key)).setStorage
      message.currentTarget (U256.toBeBytes key) new = .ok state') :
    HoareG fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      fun evm => ∃ frame, frame.payer = substate.frame.payer ∧
        frame.senderApproved = substate.frame.senderApproved ∧
        At code message (pc + 1) rest memory
          (gas - sstoreTotalCost fork
            (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
            (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
          state'
          { substate with
            accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes key))
            -- It adds the refund of the write.
            refundCounter := substate.refundCounter + sstoreRefund fork
              (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
              (state.getStorage message.currentTarget (U256.toBeBytes key)) new
            -- A frame transaction records the frame of the slot charge, by EIP-8141.
            frame } returnData evm := by
  apply At.ruleG hlt hbyte (ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
    instruction_sstore (fun _ => rfl) runMono_sstore
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hm hg hs hss haccess
  obtain ⟨after, frame, h, hp, ha, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
    sstoreStep_eq_frame hfork hst hstatic hstipend hgas hset
  exact ⟨after, h, frame, hp, ha, by rw [a1, hcode], by rw [a2, hj], a3, by rw [a4, hpc], a5,
    by rw [a6, hmem], a7, by rw [a8, hrun], by rw [a9, herr], by rw [ao, hout], a10, a11,
    by rw [a12, hrd]⟩

/-- From Berlin, with one counter of gas, SSTORE writes a word to a slot of the current account.

From Glamsterdam, a frame transaction falls outside this exact substate.

There a slot charge of state gas records the frame of the slot, by EIP-8141. -/
theorem sstore
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the key, the new word, the rest, whether the slot is cold or warm, and the state after.
    {key new : U256}
    {rest : List U256} {access : AccessKind} {state' : State.TransactionState}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x55`, the opcode SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- From Glamsterdam, a frame transaction records the frame of each slot charge, by EIP-8141.
    (plain : fork < .glamsterdam ∨ message.txEnv.frame = none)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < gas)
    -- The frame holds the execution gas and the state gas, which is zero before Glamsterdam.
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    -- The write needs the account of the current address, and gives the state `state'`.
    (hset : (state.recordStorageRead message.currentTarget (U256.toBeBytes key)).setStorage
      message.currentTarget (U256.toBeBytes key) new = .ok state') :
    -- From the running frame with the key and the new word on top, the steps reach a frame.
    Hoare fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the key and the new word popped.
      (At code message (pc + 1) rest memory
        -- The frame pays the execution gas and the state gas of the write.
        (gas - sstoreTotalCost fork
          (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
          (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
        -- The state is `state'`, the result of the write.
        state'
        -- The slot joins the accessed keys of the current account.
        { substate with
          accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key))
          -- It adds the refund of the write, and the return data stays.
          refundCounter := substate.refundCounter + sstoreRefund fork
            (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
            (state.getStorage message.currentTarget (U256.toBeBytes key)) new } returnData) :=
  (sstoreG hfork hlt hbyte hstatic plain haccess hstipend hgas hset).toHoare

/-- From Berlin, with one counter of gas, SSTORE writes a word to a slot of the current account.

This holds in any transaction, and leaves open the record of the frame transaction.

That record keeps the payer and the approval of the sender. -/
theorem sstore_frame (hfork : .berlin ≤ fork) {key new : U256}
    {rest : List U256} {access : AccessKind} {state' : State.TransactionState}
    -- The frame is not static, so it may change the state.
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < gas)
    -- The frame pays execution gas and state gas.
    --
    -- Before Glamsterdam, the state gas is zero.
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    -- The write needs the account of the current address, and gives the state `state'`.
    (hset : (state.recordStorageRead message.currentTarget (U256.toBeBytes key)).setStorage
      message.currentTarget (U256.toBeBytes key) new = .ok state') :
    Hoare fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      fun evm => ∃ frame, frame.payer = substate.frame.payer ∧
        frame.senderApproved = substate.frame.senderApproved ∧
        At code message (pc + 1) rest memory
          (gas - sstoreTotalCost fork
            (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
            (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
          state'
          { substate with
            accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes key))
            -- It adds the refund of the write.
            refundCounter := substate.refundCounter + sstoreRefund fork
              (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
              (state.getStorage message.currentTarget (U256.toBeBytes key)) new
            -- A frame transaction records the frame of the slot charge, by EIP-8141.
            frame } returnData evm :=
  (sstoreG_frame hfork hlt hbyte hstatic haccess hstipend hgas hset).toHoare

/-- From Berlin, with one counter of gas, SSTORE to a slot of the current account, which exists. -/
theorem sstore_of_accountG
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the key, the new word, the rest of the stack, and whether the slot is cold or warm.
    {key new : U256} {rest : List U256} {access : AccessKind}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x55`, the opcode SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- From Glamsterdam, a frame transaction records the frame of each slot charge, by EIP-8141.
    (plain : fork < .glamsterdam ∨ message.txEnv.frame = none)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < gas)
    -- The frame holds the execution gas and the state gas, which is zero before Glamsterdam.
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    -- The current account exists in the state.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true) :
    -- There is a state `state'`, the one that the write gives.
    ∃ state' : State.TransactionState,
      -- That state holds `new` in the slot.
      state'.getStorage message.currentTarget (U256.toBeBytes key) = new ∧
      -- That state keeps every other slot of every address.
      (∀ other slot, other ≠ message.currentTarget ∨ slot ≠ U256.toBeBytes key →
        state'.getStorage other slot = state.getStorage other slot) ∧
      -- It keeps the words of storage from before the transaction.
      state'.getStorageOriginal = state.getStorageOriginal ∧
      -- It keeps every account.
      (∀ other, state'.getAccountOptional other = state.getAccountOptional other) ∧
      -- It keeps every code.
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) ∧
      -- It keeps the state of the block.
      state'.blockState = state.blockState ∧
      -- From the running frame with the key and the new word on top, the steps reach a frame.
      HoareG fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
        -- That frame is at the next instruction, with the key and the new word popped.
        (At code message (pc + 1) rest memory
          -- The frame pays the execution gas and the state gas of the write.
          (gas - sstoreTotalCost fork
            (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
            (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
          -- The state is `state'`, the result of the write.
          state'
          -- The slot joins the accessed keys of the current account.
          { substate with
            accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes key))
            -- It adds the refund of the write, and the return data stays.
            refundCounter := substate.refundCounter + sstoreRefund fork
              (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
              (state.getStorage message.currentTarget (U256.toBeBytes key)) new } returnData) := by
  -- Recording the read keeps the account, so the write succeeds.
  obtain ⟨state', hset⟩ := State.TransactionState.exists_setStorage (U256.toBeBytes key) new
    (tx := state.recordStorageRead message.currentTarget (U256.toBeBytes key))
    (by rw [(State.TransactionState.recordStorageRead_reads state _ message.currentTarget _
      (U256.toBeBytes key) default).1]; exact hacc)
  refine ⟨state', State.TransactionState.getStorage_setStorage_self hset, fun other slot hne => ?_,
    ?_, fun other => ?_, fun codeHash => ?_,
    by rw [State.TransactionState.blockState_setStorage hset]; rfl,
    sstoreG hfork hlt hbyte hstatic plain haccess hstipend hgas hset⟩
  · rw [State.TransactionState.getStorage_setStorage_of_ne hset hne]
    exact (State.TransactionState.recordStorageRead_reads state _ other _ slot default).2.1
  · rw [State.TransactionState.getStorageOriginal_setStorage hset]
    funext other slot
    exact (State.TransactionState.recordStorageRead_reads state _ other _ slot default).2.2.1
  · rw [State.TransactionState.getAccountOptional_setStorage hset]
    exact (State.TransactionState.recordStorageRead_reads state _ other _
      (U256.toBeBytes key) default).1
  · rw [State.TransactionState.getCode_setStorage hset]
    exact (State.TransactionState.recordStorageRead_reads state _ message.currentTarget _
      (U256.toBeBytes key) codeHash).2.2.2.1

/-- From Berlin, with one counter of gas, SSTORE to a slot of the current account.

This holds in any transaction.

It is as outside a frame transaction, but leaves open the record of the frame transaction.

That record keeps the payer and the approval of the sender.

It holds over the steps from frames that are monotone in gas. -/
theorem sstore_of_accountG_frame (hfork : .berlin ≤ fork)
    {key new : U256} {rest : List U256} {access : AccessKind}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    (hstipend : CALL_STIPEND < gas)
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true) :
    ∃ state' : State.TransactionState,
      -- The write then gives a state that holds `new` in the slot.
      state'.getStorage message.currentTarget (U256.toBeBytes key) = new ∧
      -- That state keeps every other slot of every address.
      (∀ other slot, other ≠ message.currentTarget ∨ slot ≠ U256.toBeBytes key →
        state'.getStorage other slot = state.getStorage other slot) ∧
      -- It also keeps the words before the transaction, the accounts, the codes and the block.
      state'.getStorageOriginal = state.getStorageOriginal ∧
      (∀ other, state'.getAccountOptional other = state.getAccountOptional other) ∧
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) ∧
      state'.blockState = state.blockState ∧
      -- It keeps the pending code hashes.
      state'.pendingCode = state.pendingCode ∧
      HoareG fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
        fun evm => ∃ frame, frame.payer = substate.frame.payer ∧
          frame.senderApproved = substate.frame.senderApproved ∧
          At code message (pc + 1) rest memory
            (gas - sstoreTotalCost fork
              (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
              (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
            state'
            { substate with
              accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
                ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                  (U256.toBeBytes key))
              refundCounter := substate.refundCounter + sstoreRefund fork
                (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
                (state.getStorage message.currentTarget (U256.toBeBytes key)) new
              frame } returnData evm := by
  -- Recording the read keeps the account, so the write succeeds.
  obtain ⟨state', hset⟩ := State.TransactionState.exists_setStorage (U256.toBeBytes key) new
    (tx := state.recordStorageRead message.currentTarget (U256.toBeBytes key))
    (by rw [(State.TransactionState.recordStorageRead_reads state _ message.currentTarget _
      (U256.toBeBytes key) default).1]; exact hacc)
  refine ⟨state', State.TransactionState.getStorage_setStorage_self hset, fun other slot hne => ?_,
    ?_, fun other => ?_, fun codeHash => ?_,
    by rw [State.TransactionState.blockState_setStorage hset]; rfl,
    (State.TransactionState.pendingCode_setStorage hset).trans rfl,
    sstoreG_frame hfork hlt hbyte hstatic haccess hstipend hgas hset⟩
  · rw [State.TransactionState.getStorage_setStorage_of_ne hset hne]
    exact (State.TransactionState.recordStorageRead_reads state _ other _ slot default).2.1
  · rw [State.TransactionState.getStorageOriginal_setStorage hset]
    funext other slot
    exact (State.TransactionState.recordStorageRead_reads state _ other _ slot default).2.2.1
  · rw [State.TransactionState.getAccountOptional_setStorage hset]
    exact (State.TransactionState.recordStorageRead_reads state _ other _
      (U256.toBeBytes key) default).1
  · rw [State.TransactionState.getCode_setStorage hset]
    exact (State.TransactionState.recordStorageRead_reads state _ message.currentTarget _
      (U256.toBeBytes key) codeHash).2.2.2.1

/-- From Berlin, with one counter of gas, SSTORE to a slot of the current account, which exists. -/
theorem sstore_of_account
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the key, the new word, the rest of the stack, and whether the slot is cold or warm.
    {key new : U256} {rest : List U256} {access : AccessKind}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x55`, the opcode SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- From Glamsterdam, a frame transaction records the frame of each slot charge, by EIP-8141.
    (plain : fork < .glamsterdam ∨ message.txEnv.frame = none)
    -- The slot is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < gas)
    -- The frame holds the execution gas and the state gas, which is zero before Glamsterdam.
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    -- The current account exists in the state.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true) :
    -- There is a state `state'`, the one that the write gives.
    ∃ state' : State.TransactionState,
      -- That state holds `new` in the slot.
      state'.getStorage message.currentTarget (U256.toBeBytes key) = new ∧
      -- That state keeps every other slot of every address.
      (∀ other slot, other ≠ message.currentTarget ∨ slot ≠ U256.toBeBytes key →
        state'.getStorage other slot = state.getStorage other slot) ∧
      -- It keeps the words of storage from before the transaction.
      state'.getStorageOriginal = state.getStorageOriginal ∧
      -- It keeps every account.
      (∀ other, state'.getAccountOptional other = state.getAccountOptional other) ∧
      -- It keeps every code.
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) ∧
      -- It keeps the state of the block.
      state'.blockState = state.blockState ∧
      -- From the running frame with the key and the new word on top, the steps reach a frame.
      Hoare fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
        -- That frame is at the next instruction, with the key and the new word popped.
        (At code message (pc + 1) rest memory
          -- The frame pays the execution gas and the state gas of the write.
          (gas - sstoreTotalCost fork
            (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
            (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
          -- The state is `state'`, the result of the write.
          state'
          -- The slot joins the accessed keys of the current account.
          { substate with
            accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes key))
            -- It adds the refund of the write, and the return data stays.
            refundCounter := substate.refundCounter + sstoreRefund fork
              (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
              (state.getStorage message.currentTarget (U256.toBeBytes key)) new } returnData) := by
  obtain ⟨state', h1, h2, h3, h4, h5, h6, h⟩ :=
    sstore_of_accountG hfork hlt hbyte hstatic plain haccess hstipend hgas hacc
  exact ⟨state', h1, h2, h3, h4, h5, h6, h.toHoare⟩

/-- From Berlin, with one counter of gas, SSTORE to a slot of the current account, which exists.

This holds in any transaction, and leaves open the record of the frame transaction.

That record keeps the payer and the approval of the sender.

The rest is as for SSTORE: a frame that may change the state, more than 2300 gas, and the charge. -/
theorem sstore_of_account_frame (hfork : .berlin ≤ fork)
    {key new : U256} {rest : List U256} {access : AccessKind}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    (hstipend : CALL_STIPEND < gas)
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true) :
    ∃ state' : State.TransactionState,
      -- The write then gives a state that holds `new` in the slot.
      state'.getStorage message.currentTarget (U256.toBeBytes key) = new ∧
      -- That state keeps every other slot of every address.
      (∀ other slot, other ≠ message.currentTarget ∨ slot ≠ U256.toBeBytes key →
        state'.getStorage other slot = state.getStorage other slot) ∧
      -- It also keeps the words before the transaction, the accounts, the codes and the block.
      state'.getStorageOriginal = state.getStorageOriginal ∧
      (∀ other, state'.getAccountOptional other = state.getAccountOptional other) ∧
      (∀ codeHash, state'.getCode codeHash = state.getCode codeHash) ∧
      state'.blockState = state.blockState ∧
      -- It keeps the pending code hashes.
      state'.pendingCode = state.pendingCode ∧
      Hoare fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
        fun evm => ∃ frame, frame.payer = substate.frame.payer ∧
          frame.senderApproved = substate.frame.senderApproved ∧
          At code message (pc + 1) rest memory
            (gas - sstoreTotalCost fork
              (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
              (state.getStorage message.currentTarget (U256.toBeBytes key)) new access)
            state'
            { substate with
              accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
                ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                  (U256.toBeBytes key))
              refundCounter := substate.refundCounter + sstoreRefund fork
                (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
                (state.getStorage message.currentTarget (U256.toBeBytes key)) new
              frame } returnData evm := by
  obtain ⟨state', h1, h2, h3, h4, h5, h6, h7, h⟩ :=
    sstore_of_accountG_frame hfork hlt hbyte hstatic haccess hstipend hgas hacc
  exact ⟨state', h1, h2, h3, h4, h5, h6, h7, h.toHoare⟩

/-- Recording the access of a slot twice records it once. -/
theorem insert_insert_getD_self (substate : Substate) (address : Address) (key : Bytes32) :
    (substate.accessedStorageKeys.insert address
        ((substate.accessedStorageKeys.getD address ∅).insert key)).insert address
        (((substate.accessedStorageKeys.insert address
          ((substate.accessedStorageKeys.getD address ∅).insert key)).getD address ∅).insert key) =
      substate.accessedStorageKeys.insert address
        ((substate.accessedStorageKeys.getD address ∅).insert key) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro other
  by_cases h : other = address
  · subst h
    simp only [Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getD_insert_self]
    congr 1
    ext x
    simp only [Std.ExtTreeSet.mem_insert]
    exact or_self_left
  · simp [Std.ExtTreeMap.getElem?_insert, Ne.symm h]

/-- A slot whose access is recorded is warm: it is among the accessed keys of its address. -/
theorem mem_insert_getD_self (substate : Substate) (address : Address) (key : Bytes32) :
    key ∈ (substate.accessedStorageKeys.insert address
      ((substate.accessedStorageKeys.getD address ∅).insert key)).getD address ∅ := by
  simp [Std.ExtTreeMap.getD_insert_self]

/-- Recording the access of a slot leaves every other slot as cold or warm as it was. -/
theorem mem_insert_getD_of_ne (substate : Substate) {address other : Address}
    {key slot : Bytes32} (hne : other ≠ address ∨ slot ≠ key) :
    slot ∈ (substate.accessedStorageKeys.insert address
      ((substate.accessedStorageKeys.getD address ∅).insert key)).getD other ∅ ↔
      slot ∈ substate.accessedStorageKeys.getD other ∅ := by
  by_cases h : other = address
  · subst h
    have hk : slot ≠ key := hne.resolve_left (fun h => h rfl)
    simp only [Std.ExtTreeMap.getD_insert_self, Std.ExtTreeSet.mem_insert]
    exact ⟨fun h => h.resolve_left fun he => hk (Std.compare_eq_iff_eq.mp he).symm, Or.inr⟩
  · simp [Std.ExtTreeMap.getD_insert, Ne.symm h]

/-- From Berlin, SLOAD costs at least 100, the price of a warm slot. -/
theorem le_sloadCost (hfork : .berlin ≤ fork) (access : AccessKind) :
    100 ≤ sloadCost fork access := by
  rw [sloadCost_of_berlin hfork]
  cases access <;> decide

/-- GAS pushes the gas left after its own price of 2, for 2 gas.

The word is the gas left modulo `2 ^ 256`.

It has no form over the steps from frames that are monotone in gas, since it pushes the gas left. -/
theorem gas_rule (hlt : pc < code.size) (hbyte : code[pc] = 0x5a) (hgas : 2 ≤ gas)
    (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (At code message pc stack memory gas state substate returnData)
      (At code message (pc + 1) (BitVec.ofNat 256 (gas - 2) :: stack) memory (gas - 2) state
        substate returnData) := by
  apply At.rule hlt hbyte (ofByte_of_decode (op := .gas) rfl (Fork.frontier_le _)) rfl
    (fun _ => rfl)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  rw [readFrame_of_length_lt (by rw [hst]; exact hstack),
    charge_nat (by rw [hg, show OPCODE_GAS = 2 from rfl]; exact hgas)]
  refine ⟨_, rfl, hcode, hj, hm, by simp [hpc], ?_, hmem, by simp [hg, OPCODE_GAS, BASE], hrun,
    herr, hout, hs, hss, hrd⟩
  simp [hst, hg, OPCODE_GAS, BASE, GasMeter.gasLeft]

/-- From Berlin to before Glamsterdam, a read of another account costs 2600 cold and 100 warm.

These are the prices of EIP-2929; from Glamsterdam, EIP-8038 changes them. -/
theorem externalBaseCost_of_berlin (hfork : .berlin ≤ fork) (hglam : fork < .glamsterdam)
    (access : AccessKind) :
    externalBaseCost fork access = if access = .cold then 2600 else 100 := by
  have hng : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  cases access <;> simp [externalBaseCost, hfork, hng, accountAccessCost, WARM_ACCESS]

/-- From Berlin, EXTCODESIZE pushes the size of the code of an account. -/
theorem extcodesize_of_berlin_leG
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the word, the rest of the stack, whether the address is cold or warm, and its code `c`.
    {word : U256} {rest : List U256} {access : AccessKind} {c : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x3b`, the opcode EXTCODESIZE.
    (hbyte : code[pc] = 0x3b)
    -- The address is the low 20 bytes of the word, and the state holds the code `c` of its account.
    (hcode : state.getCode (state.getAccount (Base.toAddressMasked word)).codeHash = .ok c)
    -- The address is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (Base.toAddressMasked word) substate.accessedAddresses = access)
    -- The frame holds the access price, and from Glamsterdam a warm access to read the code.
    (hgas : externalBaseCost fork access ≤ gas)
    -- A pure frame halts on EXTCODESIZE, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The triple is over the steps from frames that are monotone in gas.
    HoareG fork
      -- From the running frame with the word on top of the stack, the steps reach a frame.
      (At code message pc (word :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the size of `c` in place of the word.
      (At code message (pc + 1) (BitVec.ofNat 256 c.size :: rest) memory
        -- The frame pays the access price, and from Glamsterdam a warm access to read the code.
        (gas - externalBaseCost fork access)
        -- The state records the read of the account.
        (state.recordAccountRead (Base.toAddressMasked word))
        -- The address joins the accessed addresses, and the return data stays.
        { substate with
          accessedAddresses :=
            substate.accessedAddresses.insert (Base.toAddressMasked word) } returnData) := by
  apply At.ruleG hlt hbyte (ofByte_of_decode (op := .extcodesize) rfl (Fork.frontier_le _)) rfl
    (by simp [hpure]) runMono_extcodesize
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  have found : (evm.state.getAccountCode (Base.toAddressMasked word)).mapError EvmError.state =
      .ok c := by
    simp [TransactionState.getAccountCode, hs, hcode, Except.mapError]
  rw [extcodesizeStep_of_getAccountCode hst found]
  simp only [accessAddress, hfork, ↓reduceIte, hss, haccess, hg, charge_nat hgas]
  exact ⟨_, rfl, hc, hj, hm, by simp [hpc], rfl, hmem, rfl, hrun, herr, hout, by simp [hs],
    by simp, hrd⟩

/-- From Berlin, EXTCODESIZE pushes the size of the code of an account. -/
theorem extcodesize_of_berlin_le
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the word, the rest of the stack, whether the address is cold or warm, and its code `c`.
    {word : U256} {rest : List U256}
    {access : AccessKind} {c : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x3b`, the opcode EXTCODESIZE.
    (hbyte : code[pc] = 0x3b)
    -- The address is the low 20 bytes of the word, and the state holds the code `c` of its account.
    (hcode : state.getCode (state.getAccount (Base.toAddressMasked word)).codeHash = .ok c)
    -- The address is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (Base.toAddressMasked word) substate.accessedAddresses = access)
    -- The frame holds the access price, and from Glamsterdam a warm access to read the code.
    (hgas : externalBaseCost fork access ≤ gas)
    -- A pure frame halts on EXTCODESIZE, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From the running frame with the word on top of the stack, the steps reach a frame.
    Hoare fork (At code message pc (word :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the size of `c` in place of the word.
      (At code message (pc + 1) (BitVec.ofNat 256 c.size :: rest) memory
        -- The frame pays the access price, and from Glamsterdam a warm access to read the code.
        (gas - externalBaseCost fork access)
        -- The state records the read of the account.
        (state.recordAccountRead (Base.toAddressMasked word))
        -- The address joins the accessed addresses, and the return data stays.
        { substate with
          accessedAddresses :=
            substate.accessedAddresses.insert (Base.toAddressMasked word) } returnData) :=
  (extcodesize_of_berlin_leG hfork hlt hbyte hcode haccess hgas hpure).toHoare

/-- From Berlin to before Glamsterdam, EXTCODESIZE pushes the size of the code of an account. -/
theorem extcodesizeG
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam.
    (hglam : fork < .glamsterdam)
    -- Take the word, the rest of the stack, whether the address is cold or warm, and its code `c`.
    {word : U256}
    {rest : List U256} {access : AccessKind} {c : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x3b`, the opcode EXTCODESIZE.
    (hbyte : code[pc] = 0x3b)
    -- The address is the low 20 bytes of the word, and the state holds the code `c` of its account.
    (hcode : state.getCode (state.getAccount (Base.toAddressMasked word)).codeHash = .ok c)
    -- The address is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (Base.toAddressMasked word) substate.accessedAddresses = access)
    -- The frame holds 2600 gas for a cold address, or 100 for a warm one.
    (hgas : (if access = .cold then 2600 else 100) ≤ gas)
    -- A pure frame halts on EXTCODESIZE, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From the running frame with the word on top of the stack, the steps reach a frame.
    HoareG fork (At code message pc (word :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the size of `c` in place of the word.
      (At code message (pc + 1) (BitVec.ofNat 256 c.size :: rest) memory
        -- The frame pays 2600 for a cold address, or 100 for a warm one.
        (gas - if access = .cold then 2600 else 100)
        -- The state records the read of the account.
        (state.recordAccountRead (Base.toAddressMasked word))
        -- The address joins the accessed addresses, and the return data stays.
        { substate with
          accessedAddresses :=
            substate.accessedAddresses.insert (Base.toAddressMasked word) } returnData) := by
  rw [← externalBaseCost_of_berlin hfork hglam access] at hgas ⊢
  exact extcodesize_of_berlin_leG hfork hlt hbyte hcode haccess hgas hpure

/-- From Berlin to before Glamsterdam, EXTCODESIZE pushes the size of the code of an account. -/
theorem extcodesize
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam.
    (hglam : fork < .glamsterdam)
    -- Take the word, the rest of the stack, whether the address is cold or warm, and its code `c`.
    {word : U256}
    {rest : List U256} {access : AccessKind} {c : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is `0x3b`, the opcode EXTCODESIZE.
    (hbyte : code[pc] = 0x3b)
    -- The address is the low 20 bytes of the word, and the state holds the code `c` of its account.
    (hcode : state.getCode (state.getAccount (Base.toAddressMasked word)).codeHash = .ok c)
    -- The address is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (Base.toAddressMasked word) substate.accessedAddresses = access)
    -- The frame holds 2600 gas for a cold address, or 100 for a warm one.
    (hgas : (if access = .cold then 2600 else 100) ≤ gas)
    -- A pure frame halts on EXTCODESIZE, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From the running frame with the word on top of the stack, the steps reach a frame.
    Hoare fork (At code message pc (word :: rest) memory gas state substate returnData)
      -- That frame is at the next instruction, with the size of `c` in place of the word.
      (At code message (pc + 1) (BitVec.ofNat 256 c.size :: rest) memory
        -- The frame pays 2600 for a cold address, or 100 for a warm one.
        (gas - if access = .cold then 2600 else 100)
        -- The state records the read of the account.
        (state.recordAccountRead (Base.toAddressMasked word))
        -- The address joins the accessed addresses, and the return data stays.
        { substate with
          accessedAddresses :=
            substate.accessedAddresses.insert (Base.toAddressMasked word) } returnData) :=
  (extcodesizeG hfork hglam hlt hbyte hcode haccess hgas hpure).toHoare

end EthLib.Execution.Evm.Logic
