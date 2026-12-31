module

public import EthLib.Execution.Proofs.Evm.Logic.Rules
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData

/-!
# Proofs: rules for the opcodes that write bytes to memory

Each rule grows memory to hold the range it writes, pays that growth, then writes the bytes.

- MSTORE8 writes the lowest byte of a word, for 3 gas.
- MCOPY, from Dencun, copies a range of memory, for 3 gas and 3 gas a word, by EIP-5656.
- CALLDATACOPY and CODECOPY copy a range of the call data or the code, for 3 gas and 3 gas a word.
- RETURNDATACOPY, from Byzantium, copies a range of the return data, for 3 gas and 3 gas a word.
- EXTCODECOPY copies a range of the code of an account, for its access and 3 gas a word.

A copy from the call data or a code reads zeros past its end.

Sources: EIP-211, EIP-2929, EIP-5656 and EIP-8038.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)
open GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- MSTORE8 runs the store of a byte to memory. -/
theorem instruction_mstore8 : instruction (Meter := Nat) fork .mstore8 = some mstore8Step := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- MCOPY runs the copy of a range of memory. -/
theorem instruction_mcopy : instruction (Meter := Nat) fork .mcopy = some mcopyStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- CALLDATACOPY runs the copy of the call data to memory. -/
theorem instruction_calldatacopy {Meter : Type} [GasMeter Meter] :
    instruction (Meter := Meter) fork .calldatacopy =
      some fun evm => copyToMemory OPCODE_CALLDATACOPY_BASE evm.message.calldata evm := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- CODECOPY runs the copy of the code to memory. -/
theorem instruction_codecopy : instruction (Meter := Nat) fork .codecopy =
    some fun evm => copyToMemory OPCODE_CODECOPY_BASE evm.code evm := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- RETURNDATACOPY runs the copy of the return data to memory. -/
theorem instruction_returndatacopy :
    instruction (Meter := Nat) fork .returndatacopy = some returndatacopyStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, HOrElse.hOrElse,
    OrElse.orElse, Option.orElse]

/-- EXTCODECOPY runs the copy of the code of an account to memory. -/
theorem instruction_extcodecopy :
    instruction (Meter := Nat) fork .extcodecopy = some extcodecopyStep := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- MSTORE8 writes the lowest byte of a word at an offset, after memory grows to hold it. -/
theorem mstore8 {start value : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is MSTORE8, 0x53.
    (hbyte : code[pc] = 0x53)
    -- The frame holds at least 3 gas and the price of the growth of memory to hold the byte.
    (hgas : 3 + (extendMemory memory.size [(start, 1)]).cost ≤ gas) :
    -- The rule starts from a frame at the opcode, with the offset and the word on top of its stack.
    Hoare fork (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- The frame moves to the next opcode, with the two words popped.
      (At code message (pc + 1) rest
        -- Memory grows to hold the byte, and the lowest byte of the word is written at the offset.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, 1)]).expandBy)
          start.toNat ⟨#[UInt8.ofNat value.toNat]⟩)
        -- The frame pays 3 and the growth of memory.
        (gas - (3 + (extendMemory memory.size [(start, 1)]).cost)) state substate returnData) := by
  apply At.rule hlt hbyte (ofByte_of_decode (op := .mstore8) rfl (Fork.frontier_le _))
    instruction_mstore8 (fun _ => rfl)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hmem hg
  have hcost : OPCODE_MSTORE8_BASE = 3 := rfl
  rw [mstore8Step_cons hst]
  dsimp only
  rw [hcost, charge_nat hgas]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun, herr, hout, hs, hss, hrd⟩

/-- From Dencun, MCOPY copies a range of memory to a destination, by EIP-5656. -/
theorem mcopy
    -- The fork is Dencun or later, where EIP-5656 adds MCOPY.
    (hfork : .dencun ≤ fork)
    -- The destination, the source and the length, and the stack below them.
    {destination source length : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is MCOPY, 0x5e.
    (hbyte : code[pc] = 0x5e)
    -- The frame holds at least 3 gas, 3 gas a word and the growth of memory for both ranges.
    (hgas : 3 + 3 * wordCount length.toNat +
      (extendMemory memory.size [(source, length), (destination, length)]).cost ≤ gas) :
    -- The rule starts from a frame at the opcode, with the destination, the source and the length.
    Hoare fork (At code message pc (destination :: source :: length :: rest) memory gas state
        substate returnData)
      -- The frame moves to the next opcode, with the three words popped.
      (At code message (pc + 1) rest
        -- Memory first grows to hold both ranges, then the range is written at the destination.
        (memoryWrite (memoryExtend memory
            (extendMemory memory.size [(source, length), (destination, length)]).expandBy)
          destination.toNat
          -- The bytes written are those at the source, read after that growth.
          (memoryReadBytes (memoryExtend memory
            (extendMemory memory.size [(source, length), (destination, length)]).expandBy)
            source.toNat length.toNat))
        -- The frame pays 3, 3 gas a word and the growth of memory.
        (gas - (3 + 3 * wordCount length.toNat +
          (extendMemory memory.size [(source, length), (destination, length)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) := by
  apply At.rule hlt hbyte (ofByte_of_decode (op := .mcopy) rfl hfork) instruction_mcopy
    (fun _ => rfl)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hmem hg
  have hcost : OPCODE_MCOPY_BASE = 3 := rfl
  have hword : OPCODE_COPY_PER_WORD = 3 := rfl
  rw [mcopyStep_cons hst]
  dsimp only
  rw [hcost, hword, charge_nat hgas]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun, herr, hout, hs, hss, hrd⟩

/-- A copy of a buffer to memory, at the program counter of an opcode, by a rule monotone in gas. -/
theorem copyWithG {byte : UInt8} {op : Op} {base : Nat} {data : Evm fork Nat → ByteArray}
    -- The buffer, the offset in memory, the offset in the buffer, the size, and the stack below.
    {buffer : ByteArray} {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, `byte` decodes to the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` copies the data `data` of the frame to memory, at base price `base`.
    (hrun : instruction fork op = some fun evm => copyToMemory base (data evm) evm)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The data is `buffer` in every frame that has the code and the message of this frame.
    (hdata : ∀ evm, evm.code = code → evm.message = message → data evm = buffer)
    -- The frame holds at least the base price, 3 gas a word and the growth of memory.
    (hgas : base + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost ≤
      gas) :
    -- The rule starts from a frame at the opcode, with the two offsets and the size on top.
    HoareG fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame moves to the next opcode, with the three words popped.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range, which gets the buffer from `offset`, padded with zeros.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead buffer offset.toNat size.toNat).toArray⟩)
        -- The frame pays the base price, 3 gas a word and the growth of memory.
        (gas - (base + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) := by
  apply At.ruleG_of_follows hlt hbyte decoded hrun admitted
  · rintro _ ⟨hc, -, hm, -⟩ k low rfl
    -- Both frames copy the same bytes, since adding gas leaves the code and message alone.
    rw [hdata low hc hm, hdata (addGas k low) hc hm]
    exact runMono_copyToMemory base buffer low k
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun', herr, hout, hs, hss, hrd⟩
  have hword : OPCODE_COPY_PER_WORD = 3 := rfl
  rw [copyToMemory_cons hst, hdata evm hcode hm]
  dsimp only
  rw [hword, hmem, hg, charge_nat hgas]
  exact ⟨_, rfl, hcode, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun', herr, hout, hs, hss, hrd⟩

/-- A copy of a buffer to memory, at the program counter of an opcode that runs it. -/
theorem copyWith {byte : UInt8} {op : Op} {base : Nat} {data : Evm fork Nat → ByteArray}
    -- The buffer, the offset in memory, the offset in the buffer, the size, and the stack below.
    {buffer : ByteArray} {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, `byte` decodes to the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The instruction of `op` copies the data `data` of the frame to memory, at base price `base`.
    (hrun : instruction fork op = some fun evm => copyToMemory base (data evm) evm)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The data is `buffer` in every frame that has the code and the message of this frame.
    (hdata : ∀ evm, evm.code = code → evm.message = message → data evm = buffer)
    -- The frame holds at least the base price, 3 gas a word and the growth of memory.
    (hgas : base + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost ≤
      gas) :
    -- The rule starts from a frame at the opcode, with the two offsets and the size on top.
    Hoare fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame moves to the next opcode, with the three words popped.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range, which gets the buffer from `offset`, padded with zeros.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead buffer offset.toNat size.toNat).toArray⟩)
        -- The frame pays the base price, 3 gas a word and the growth of memory.
        (gas - (base + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (copyWithG hlt hbyte decoded hrun admitted hdata hgas).toHoare

/-- CALLDATACOPY copies a range of the call data to memory, in a step monotone in gas. -/
theorem calldatacopyG {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALLDATACOPY, 0x37.
    (hbyte : code[pc] = 0x37)
    -- The frame holds at least 3 gas, 3 gas a word and the growth of memory.
    (hgas : 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost ≤
      gas) :
    -- The rule starts from a frame at the opcode, with the two offsets and the size on top.
    HoareG fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame moves to the next opcode, with the three words popped.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range, which gets the call data from `offset`, with zeros.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead message.calldata offset.toNat size.toNat).toArray⟩)
        -- The frame pays 3, 3 gas a word and the growth of memory.
        (gas - (3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  copyWithG (base := OPCODE_CALLDATACOPY_BASE) hlt hbyte
    (ofByte_of_decode (op := .calldatacopy) rfl (Fork.frontier_le _)) instruction_calldatacopy
    (fun _ => rfl) (fun _ _ hm => by rw [hm]) hgas

/-- CALLDATACOPY copies a range of the call data to memory, with zeros past its end. -/
theorem calldatacopy {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALLDATACOPY, 0x37.
    (hbyte : code[pc] = 0x37)
    -- The frame holds at least 3 gas, 3 gas a word and the growth of memory.
    (hgas : 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost ≤
      gas) :
    -- The rule starts from a frame at the opcode, with the two offsets and the size on top.
    Hoare fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame moves to the next opcode, with the three words popped.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range, which gets the call data from `offset`, with zeros.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead message.calldata offset.toNat size.toNat).toArray⟩)
        -- The frame pays 3, 3 gas a word and the growth of memory.
        (gas - (3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  (calldatacopyG hlt hbyte hgas).toHoare

/-- CODECOPY copies a range of the code to memory, with zeros past its end. -/
theorem codecopy {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CODECOPY, 0x39.
    (hbyte : code[pc] = 0x39)
    -- The frame holds at least 3 gas, 3 gas a word and the growth of memory.
    (hgas : 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost ≤
      gas) :
    -- The rule starts from a frame at the opcode, with the two offsets and the size on top.
    Hoare fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame moves to the next opcode, with the three words popped.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range, which gets the code from `offset`, with zeros.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead code offset.toNat size.toNat).toArray⟩)
        -- The frame pays 3, 3 gas a word and the growth of memory.
        (gas - (3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) :=
  copyWith (base := OPCODE_CODECOPY_BASE) hlt hbyte
    (ofByte_of_decode (op := .codecopy) rfl (Fork.frontier_le _)) instruction_codecopy
    (fun _ => rfl) (fun _ hc _ => hc) hgas

/-- From Byzantium, RETURNDATACOPY copies a range of the return data to memory, by EIP-211. -/
theorem returndatacopy
    -- The fork is Byzantium or later, where EIP-211 adds RETURNDATACOPY.
    (hfork : .byzantium ≤ fork)
    -- The offset in memory, the offset in the return data, the size, and the stack below them.
    {start offset size : U256}
    {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is RETURNDATACOPY, 0x3e.
    (hbyte : code[pc] = 0x3e)
    -- The range ends within the return data: RETURNDATACOPY fails past it, by EIP-211.
    (fit : offset.toNat + size.toNat ≤ returnData.size)
    -- The frame holds at least 3 gas, 3 gas a word and the growth of memory.
    (hgas : 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost ≤
      gas) :
    -- From each frame of the first condition, the steps reach a frame of the second.
    Hoare fork
      -- The rule starts from a frame at the opcode, with the two offsets and the size on top.
      (At code message pc (start :: offset :: size :: rest) memory gas state substate returnData)
      -- The frame moves to the next opcode, with the three words popped.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range, which gets the return data from `offset`.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat (memoryReadBytes returnData offset.toNat size.toNat))
        -- The frame pays 3, 3 gas a word and the growth of memory.
        (gas - (3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost))
        -- The state, the substate and the return data stay.
        state substate returnData) := by
  apply Triple.of_step
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  have hcost : OPCODE_RETURNDATACOPY_BASE = 3 := rfl
  have hword : OPCODE_RETURNDATACOPY_PER_WORD = 3 := rfl
  have ok := returndatacopyStep_cons hst (by rw [hrd]; exact fit)
  rw [hrd] at ok
  dsimp only at ok
  rw [hcost, hword, hmem, hg, charge_nat hgas] at ok
  exact ⟨_, Step.of_code hrun hcode hpc hlt hbyte
      (ofByte_of_decode (op := .returndatacopy) rfl hfork) instruction_returndatacopy
      (fun _ => rfl) ok,
    ⟨hcode, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun, herr, hout, hs, hss, rfl⟩⟩

/-- From Berlin, EXTCODECOPY copies a range of the code of an account. -/
theorem extcodecopy_of_berlin_le
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The operands, the stack below them, whether the address is cold or warm, and its code.
    {word start offset size : U256} {rest : List U256} {access : AccessKind} {c : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is EXTCODECOPY, 0x3c.
    (hbyte : code[pc] = 0x3c)
    -- The address is the low 20 bytes of the word, and the state holds the code `c` of its account.
    (hcode : state.getCode (state.getAccount (Base.toAddressMasked word)).codeHash = .ok c)
    -- The address is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (Base.toAddressMasked word) substate.accessedAddresses = access)
    -- The gas covers the access, a warm read from Glamsterdam by EIP-8038, 3 gas a word and memory.
    (hgas : externalBaseCost fork access + 3 * wordCount size.toNat +
      (extendMemory memory.size [(start, size)]).cost ≤ gas)
    -- A pure frame halts on EXTCODECOPY, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From each frame of the first condition, the steps reach a frame of the second.
    Hoare fork
      -- The rule starts from a frame at the opcode, with the address, two offsets and the size.
      (At code message pc (word :: start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame moves to the next opcode, with the four words popped.
      (At code message (pc + 1) rest
        -- Memory grows for the range, which gets the code from `offset`, with zeros past its end.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead c offset.toNat size.toNat).toArray⟩)
        -- The frame pays the access price, 3 gas a word and the growth of memory.
        (gas - (externalBaseCost fork access + 3 * wordCount size.toNat +
          (extendMemory memory.size [(start, size)]).cost))
        -- The state records the read of the account.
        (state.recordAccountRead (Base.toAddressMasked word))
        -- The copy adds the address to the accessed addresses.
        { substate with
          accessedAddresses :=
            substate.accessedAddresses.insert (Base.toAddressMasked word) }
        -- The return data stays.
        returnData) := by
  apply At.rule hlt hbyte (ofByte_of_decode (op := .extcodecopy) rfl (Fork.frontier_le _))
    instruction_extcodecopy (by simp [hpure])
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  have found : (evm.state.getAccountCode (Base.toAddressMasked word)).mapError EvmError.state =
      .ok c := by
    simp [TransactionState.getAccountCode, hs, hcode, Except.mapError]
  have hword : OPCODE_COPY_PER_WORD = 3 := rfl
  rw [extcodecopyStep_of_getAccountCode hst found]
  simp only [accessAddress, hfork, ↓reduceIte, hss, haccess, hword, hg, hmem, charge_nat hgas]
  exact ⟨_, rfl, hc, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun, herr, hout, by simp [hs],
    by simp, hrd⟩

/-- From Berlin to before Glamsterdam, EXTCODECOPY copies a range of the code of an account. -/
theorem extcodecopy
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so the copy pays no warm read of the code.
    (hglam : fork < .glamsterdam)
    -- The operands, the stack below them, whether the address is cold or warm, and its code.
    {word start offset size : U256} {rest : List U256} {access : AccessKind} {c : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is EXTCODECOPY, 0x3c.
    (hbyte : code[pc] = 0x3c)
    -- The address is the low 20 bytes of the word, and the state holds the code `c` of its account.
    (hcode : state.getCode (state.getAccount (Base.toAddressMasked word)).codeHash = .ok c)
    -- The address is cold when the transaction has not accessed it yet, by EIP-2929.
    (haccess : AccessKind.of (Base.toAddressMasked word) substate.accessedAddresses = access)
    -- The frame holds 2600 if cold or 100 if warm, by EIP-2929, 3 gas a word and memory growth.
    (hgas : (if access = .cold then 2600 else 100) + 3 * wordCount size.toNat +
      (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- From each frame of the first condition, the steps reach a frame of the second.
    Hoare fork
      -- The rule starts from a frame at the opcode, with the address, two offsets and the size.
      (At code message pc (word :: start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame moves to the next opcode, with the four words popped.
      (At code message (pc + 1) rest
        -- Memory grows for the range, which gets the code from `offset`, with zeros past its end.
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead c offset.toNat size.toNat).toArray⟩)
        -- The frame pays 2600 or 100 for the access, 3 gas a word and the growth of memory.
        (gas - ((if access = .cold then 2600 else 100) + 3 * wordCount size.toNat +
          (extendMemory memory.size [(start, size)]).cost))
        -- The state records the read of the account.
        (state.recordAccountRead (Base.toAddressMasked word))
        -- The copy adds the address to the accessed addresses.
        { substate with
          accessedAddresses :=
            substate.accessedAddresses.insert (Base.toAddressMasked word) }
        -- The return data stays.
        returnData) := by
  rw [← externalBaseCost_of_berlin hfork hglam access] at hgas ⊢
  -- Before Hegotá, no frame is pure.
  have early : fork < .hegota := Nat.lt_of_lt_of_le hglam (by decide)
  have hpure : message.txEnv.pure = false := by
    simp only [TransactionEnvironment.pure, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (Nat.not_le_of_lt early)
  exact extcodecopy_of_berlin_le hfork hlt hbyte hcode haccess hgas hpure

end EthLib.Execution.Evm.Logic
