module

public import EthLib.Execution.Proofs.Evm.Logic.Rules
public import EthLib.Execution.Proofs.Evm.Instructions.LogData

/-!
# Proofs: a rule for LOG0 to LOG4

LOGn appends one log to the substate of the frame.

The rule holds at every fork, with one counter of gas, the meter of the forks before Glamsterdam.

It says nothing of the order of the logs of several frames.

Nor does it say anything of a log that a later revert of the frame or of a caller drops.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory : ByteArray} {gas : Nat}
  {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- LOGn runs the append of a log with `n` topics. -/
theorem instruction_log (n : Fin 5) :
    instruction (Meter := Nat) fork (.log n) = some (logStep n.val) := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- LOGn appends a log of the current address, with the `n` words below the range as its topics. -/
theorem logGA {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    -- The list `words` holds `n` words, the topics of the log.
    (hlen : words.length = n.val)
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to LOGn.
    (decoded : Op.decode byte = some (.log n))
    -- The frame may change the state, since LOGn fails in a static frame.
    (hstatic : message.isStatic = false)
    -- It pays 375, 8 for each byte of data, 375 for each topic, and the growth of memory.
    (hgas : logCost n.val size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The rule holds over the steps from frames monotone in gas that never abort with less gas.
    HoareGA fork
      -- The frame starts at `pc` with the start, the size, the `n` topics and `rest` on its stack.
      (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      -- The frame moves to the next instruction with `rest` on its stack and the same return data.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range from `start`.
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        -- It pays the price of the log and the growth of memory, and keeps the state.
        (gas - (logCost n.val size + (extendMemory memory.size [(start, size)]).cost)) state
        -- The log holds the current address, the `n` topics, and the range from `start` as data.
        { substate with
          logs := substate.logs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat }
          -- The same log is appended to the simulated logs.
          simulatedLogs := substate.simulatedLogs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat } } returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode decoded (Fork.frontier_le _)) (instruction_log n)
    (runMono_log n.val) (noAbort_log n.val)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hm hg hs hss hmem
  rw [← hlen] at hgas ⊢
  rw [logStep_cons hst]
  simp only [GasMeter.charge, Nat.not_lt.mpr hgas, ite_false, bind, Except.bind, pure,
    Except.pure, hstatic, Bool.false_eq_true]
  exact ⟨_, rfl, hcode, hj, rfl, by simp [hpc], rfl, rfl, rfl, hrun, herr, hout, rfl,
    rfl, hrd⟩

/-- LOGn appends a log of the current address, with the `n` words below the range as its topics. -/
theorem logG {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    -- The list `words` holds `n` words, the topics of the log.
    (hlen : words.length = n.val)
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to LOGn.
    (decoded : Op.decode byte = some (.log n))
    -- The frame may change the state, since LOGn fails in a static frame.
    (hstatic : message.isStatic = false)
    -- It pays 375, 8 for each byte of data, 375 for each topic, and the growth of memory.
    (hgas : logCost n.val size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The rule holds over the steps from frames that are monotone in gas.
    HoareG fork
      -- The frame starts at `pc` with the start, the size, the `n` topics and `rest` on its stack.
      (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      -- The frame moves to the next instruction with `rest` on its stack and the same return data.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range from `start`.
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        -- It pays the price of the log and the growth of memory, and keeps the state.
        (gas - (logCost n.val size + (extendMemory memory.size [(start, size)]).cost)) state
        -- The log holds the current address, the `n` topics, and the range from `start` as data.
        { substate with
          logs := substate.logs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat }
          -- The same log is appended to the simulated logs.
          simulatedLogs := substate.simulatedLogs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat } } returnData) :=
  -- The rule is first proved over the steps that also never abort with less gas.
  --
  -- That form gives the rule over the steps from frames that are monotone in gas.
  (logGA hlen hlt hbyte decoded hstatic hgas).toG

/-- LOGn appends a log of the current address, with the `n` words below the range as its topics. -/
theorem log {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    -- The list `words` holds `n` words, the topics of the log.
    (hlen : words.length = n.val)
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to LOGn.
    (decoded : Op.decode byte = some (.log n))
    -- The frame may change the state, since LOGn fails in a static frame.
    (hstatic : message.isStatic = false)
    -- It pays 375, 8 for each byte of data, 375 for each topic, and the growth of memory.
    (hgas : logCost n.val size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The rule holds over every step of the frame.
    Hoare fork
      -- The frame starts at `pc` with the start, the size, the `n` topics and `rest` on its stack.
      (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      -- The frame moves to the next instruction with `rest` on its stack and the same return data.
      (At code message (pc + 1) rest
        -- Memory grows to hold the range from `start`.
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        -- It pays the price of the log and the growth of memory, and keeps the state.
        (gas - (logCost n.val size + (extendMemory memory.size [(start, size)]).cost)) state
        -- The log holds the current address, the `n` topics, and the range from `start` as data.
        { substate with
          logs := substate.logs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat }
          -- The same log is appended to the simulated logs.
          simulatedLogs := substate.simulatedLogs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat } } returnData) :=
  -- The rule over the steps from frames monotone in gas gives the rule over the steps of the logic.
  (logG hlen hlt hbyte decoded hstatic hgas).toHoare

end EthLib.Execution.Evm.Logic
