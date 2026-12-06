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

omit [GasMeter Meter] in
/-- The pops of the topics take the words on top of the stack, in order, as the topics. -/
theorem popTopics_append {evm : Evm fork Meter} {words rest : List U256}
    (h : evm.stack.val = words ++ rest) :
    popTopics evm words.length = .ok (words.map U256.toBeBytes, { evm with stack := ⟨rest, by
      have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }) := by
  induction words generalizing evm with
  | nil =>
    simp only [List.nil_append] at h
    simp only [popTopics, List.map_nil, List.length_nil]
    rcases evm with ⟨pc, ⟨l, hl⟩⟩
    simp only at h
    subst h
    rfl
  | cons w words ih =>
    simp only [List.cons_append] at h
    have hs : evm.stack = ⟨w :: (words ++ rest), h ▸ evm.stack.property⟩ := Subtype.ext h
    simp only [List.length_cons, popTopics, popWord, hs, Stack.pop, bind, Except.bind, pure,
      Except.pure]
    rw [ih (evm := { evm with stack := ⟨words ++ rest, _⟩ }) rfl]
    rfl

variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory : ByteArray} {gas : Nat}
  {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- LOGn runs the append of a log with `n` topics. -/
theorem instruction_log (n : Fin 5) :
    instruction (Meter := Nat) fork (.log n) = some (logStep n.val) := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- LOGn appends a log of the current address, with the `n` words below the range as its topics.

The data of the log is the range of memory from `start`, after memory grows to hold it.

It pays the price of the log and the growth of memory, in a frame that may change the state.

It holds over the steps from frames that are monotone in gas and never abort with less gas. -/
theorem logGA {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    (hlen : words.length = n.val) (hlt : pc < code.size) (hbyte : code[pc] = byte)
    -- The frame may change the state, since LOGn fails in a static frame.
    (decoded : Op.decode byte = some (.log n)) (hstatic : message.isStatic = false)
    -- It pays 375, 8 for each byte of data, 375 for each topic, and the growth of memory.
    (hgas : logCost n.val size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    HoareGA fork (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      (At code message (pc + 1) rest
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        (gas - (logCost n.val size + (extendMemory memory.size [(start, size)]).cost)) state
        -- The log holds the current address, `n` topics, and a range of memory as its data.
        { substate with
          logs := substate.logs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat }
          simulatedLogs := substate.simulatedLogs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat } } returnData) := by
  apply At.ruleGA hlt hbyte (ofByte_of_decode decoded (Fork.frontier_le _)) (instruction_log n)
    (fun _ => rfl) (runMono_log n.val) (noAbort_log n.val)
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, hrd⟩
  subst hm hg hs hss hmem
  have hl := evm.stack.property
  rw [hst] at hl
  have hlr : (words ++ rest).length ≤ STACK_LIMIT := by simp at hl ⊢; omega
  have hs : evm.stack = ⟨start :: size :: (words ++ rest), hst ▸ evm.stack.property⟩ :=
    Subtype.ext hst
  have htop := popTopics_append (evm := { evm with stack := ⟨words ++ rest, hlr⟩ })
    (words := words) (rest := rest) rfl
  rw [hlen] at htop
  simp only [logStep, popWord, Stack.pop, hs, bind, Except.bind, pure, Except.pure]
  rw [htop]
  simp only [chargeGasAndMemory, chargeGas, GasMeter.charge, logCost] at hgas ⊢
  simp only [Nat.not_lt.mpr hgas, ite_false, bind, Except.bind, pure, Except.pure, hstatic,
    Bool.false_eq_true]
  exact ⟨_, rfl, hcode, hj, rfl, by simp [advance, hpc], rfl, rfl, rfl, hrun, herr, hout, rfl,
    rfl, hrd⟩

/-- LOGn appends a log of the current address, with the `n` words below the range as its topics.

The data of the log is the range of memory from `start`, after memory grows to hold it.

It pays the price of the log and the growth of memory, in a frame that may change the state.

It holds over the steps from frames that are monotone in gas. -/
theorem logG {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    (hlen : words.length = n.val) (hlt : pc < code.size) (hbyte : code[pc] = byte)
    -- The frame may change the state, since LOGn fails in a static frame.
    (decoded : Op.decode byte = some (.log n)) (hstatic : message.isStatic = false)
    -- It pays 375, 8 for each byte of data, 375 for each topic, and the growth of memory.
    (hgas : logCost n.val size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    HoareG fork (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      (At code message (pc + 1) rest
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        (gas - (logCost n.val size + (extendMemory memory.size [(start, size)]).cost)) state
        -- The log holds the current address, `n` topics, and a range of memory as its data.
        { substate with
          logs := substate.logs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat }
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

/-- LOGn appends a log of the current address, with the `n` words below the range as its topics.

The data of the log is the range of memory from `start`, after memory grows to hold it.

It pays the price of the log and the growth of memory, in a frame that may change the state. -/
theorem log {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    (hlen : words.length = n.val) (hlt : pc < code.size) (hbyte : code[pc] = byte)
    -- The frame may change the state, since LOGn fails in a static frame.
    (decoded : Op.decode byte = some (.log n)) (hstatic : message.isStatic = false)
    -- It pays 375, 8 for each byte of data, 375 for each topic, and the growth of memory.
    (hgas : logCost n.val size + (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    Hoare fork (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      (At code message (pc + 1) rest
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        (gas - (logCost n.val size + (extendMemory memory.size [(start, size)]).cost)) state
        -- The log holds the current address, `n` topics, and a range of memory as its data.
        { substate with
          logs := substate.logs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat }
          simulatedLogs := substate.simulatedLogs.push
            { address := message.currentTarget
              topics := words.map U256.toBeBytes
              data := memoryReadBytes
                (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
                start.toNat size.toNat } } returnData) :=
  -- The rule over the steps from frames monotone in gas gives the rule over the steps of the logic.
  (logG hlen hlt hbyte decoded hstatic hgas).toHoare

end EthLib.Execution.Evm.Logic
