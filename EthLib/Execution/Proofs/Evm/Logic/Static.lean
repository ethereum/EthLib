module

public import EthLib.Execution.Proofs.Evm.Logic.Log
public import EthLib.Execution.Proofs.Evm.Logic.Accounts
public import EthLib.Execution.Proofs.Evm.Logic.Call
public import EthLib.Execution.Proofs.Evm.Logic.Create
public import EthLib.Execution.Proofs.Evm.Call.StaticStep
public import EthLib.Execution.Proofs.Evm.Instructions.Static

/-!
# Proofs: a static frame neither changes the state nor emits a log

A message that STATICCALL sends is static.

In a static frame, a step at an opcode that EIP-214 forbids there stops the frame.

Those opcodes are SSTORE, LOG0 to LOG4, TSTORE, SELFDESTRUCT, CREATE, CREATE2 and CALL with a value.

A failed step that aborts the run gives no step at all, so it is not covered here.

Sources: EIP-214, EIP-1014 and EIP-1153.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 toAddressMasked)

variable {fork : Fork}

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- In a static frame, a step at SSTORE stops the frame. -/
theorem running_eq_false_of_sstore_of_isStatic (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hc, -, hm, hpc, -⟩ := hat
  cases hs with
  | next _ hstep =>
    have hin : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
    have hdec : Op.ofByte fork evm.code[evm.pc] = some .sstore := by
      simp only [hc, hpc, hbyte]
      exact ofByte_of_decode rfl (Fork.frontier_le _)
    rw [step_of_instruction hin hdec instruction_sstore] at hstep
    rcases hss : sstoreStep evm with _ | after'
    · rw [hss] at hstep
      cases hstep
    · rw [hss] at hstep
      cases hstep
      exact (sstoreStep_halts_of_isStatic (by rw [hm]; exact hstatic) hss).1
  | halt => rfl

/-- In a static frame, a step at LOGn stops the frame. -/
theorem running_eq_false_of_log_of_isStatic {n : Fin 5} {byte : UInt8} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.log n))
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hc, -, hm, hpc, -⟩ := hat
  cases hs with
  | next _ hstep =>
    have hin : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
    have hdec : Op.ofByte fork evm.code[evm.pc] = some (.log n) := by
      simp only [hc, hpc, hbyte]
      exact ofByte_of_decode decoded (Fork.frontier_le _)
    rw [step_of_instruction hin hdec (instruction_log n)] at hstep
    rcases hls : logStep n.val evm with _ | after'
    · rw [hls] at hstep
      cases hstep
    · exact absurd hls (logStep_ne_ok_of_isStatic (by rw [hm]; exact hstatic))
  | halt => rfl

/-- SELFDESTRUCT runs its step. -/
theorem instruction_selfdestruct :
    instruction (Meter := Nat) fork .selfdestruct = some (selfdestructStep fork) := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- From Dencun, in a static frame, a step at TSTORE stops the frame. -/
theorem running_eq_false_of_tstore_of_isStatic (hfork : .dencun ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x5d) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hc, -, hm, hpc, -⟩ := hat
  cases hs with
  | next _ hstep =>
    have hin : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
    have hdec : Op.ofByte fork evm.code[evm.pc] = some .tstore := by
      simp only [hc, hpc, hbyte]
      exact ofByte_of_decode rfl hfork
    rw [step_of_instruction hin hdec (instruction_tstore hfork)] at hstep
    rcases hts : tstoreStep evm with _ | after'
    · rw [hts] at hstep
      cases hstep
    · exact absurd hts (tstoreStep_ne_ok_of_isStatic (by rw [hm]; exact hstatic))
  | halt => rfl

/-- In a static frame, a step at SELFDESTRUCT stops the frame. -/
theorem running_eq_false_of_selfdestruct_of_isStatic (hlt : pc < code.size)
    (hbyte : code[pc] = 0xff) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hc, -, hm, hpc, -⟩ := hat
  cases hs with
  | next _ hstep =>
    have hin : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
    have hdec : Op.ofByte fork evm.code[evm.pc] = some .selfdestruct := by
      simp only [hc, hpc, hbyte]
      exact ofByte_of_decode rfl (Fork.frontier_le _)
    rw [step_of_instruction hin hdec instruction_selfdestruct] at hstep
    rcases hsd : selfdestructStep fork evm with _ | after'
    · rw [hsd] at hstep
      cases hstep
    · rw [hsd] at hstep
      cases hstep
      obtain ⟨_, _, paid, -, hpaid, -, -, ⟨refund, finished⟩ | ⟨error, rfl⟩⟩ :=
        selfdestructStep_eq_ok hsd
      · have dynamic := isStatic_eq_false_of_finishSelfdestruct finished
        rw [hpaid.message, hm, hstatic] at dynamic
        cases dynamic
      · rfl
  | halt => rfl

/-- In a static frame, a step at an opcode that runs the step of a creation stops the frame. -/
private theorem running_eq_false_of_createStep_of_isStatic {create2 : Bool} {byte : UInt8}
    {op : Op}
    -- The program counter is within the code, and the byte there is `byte`.
    (hlt : pc < code.size) (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes to the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of a creation.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep create2))
    -- The frame is static.
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hc, -, hm, hpc, -⟩ := hat
  cases hs with
  | next _ hstep =>
    have hin : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
    have hdec : Op.ofByte fork evm.code[evm.pc] = some op := by
      simp only [hc, hpc, hbyte]
      exact decoded
    rw [step_of_messageInstruction hin hdec hnone hrun] at hstep
    exact absurd hstep (createStep_ne_ok_of_isStatic (by rw [hm]; exact hstatic))
  | halt => rfl

/-- In a static frame, a step at CREATE stops the frame. -/
theorem running_eq_false_of_create_of_isStatic (hlt : pc < code.size)
    (hbyte : code[pc] = 0xf0) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false :=
  running_eq_false_of_createStep_of_isStatic hlt hbyte
    (ofByte_of_decode (op := .create) rfl (Fork.frontier_le _)) instruction_create
    messageInstruction_create hstatic hat hs

/-- From Constantinople, in a static frame, a step at CREATE2 stops the frame. -/
theorem running_eq_false_of_create2_of_isStatic (hfork : .constantinople ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf5) (hstatic : message.isStatic = true)
    {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false :=
  running_eq_false_of_createStep_of_isStatic hlt hbyte
    (ofByte_of_decode (op := .create2) rfl hfork) instruction_create2
    (messageInstruction_create2 hfork) hstatic hat hs

/-- In a static frame, a step at CALL that sends a value stops the frame. -/
theorem running_eq_false_of_callValue_of_isStatic
    -- The operands of the call, and the stack below them.
    {callGas to value inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The program counter is within the code, and the byte there is CALL.
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    -- The frame is static.
    (hstatic : message.isStatic = true)
    -- The call sends a value.
    (hvalue : value ≠ 0)
    {evm after : Evm fork Nat}
    (hat : At code message pc
      (callGas :: to :: value :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
      memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hc, -, hm, hpc, hst, -⟩ := hat
  cases hs with
  | next _ hstep =>
    have hin : evm.pc < evm.code.size := by rw [hc, hpc]; exact hlt
    have hdec : Op.ofByte fork evm.code[evm.pc] = some .call := by
      simp only [hc, hpc, hbyte]
      exact ofByte_of_decode rfl (Fork.frontier_le _)
    rw [step_of_messageInstruction hin hdec instruction_call messageInstruction_call] at hstep
    obtain ⟨stack, hp⟩ : ∃ stack : Stack, popCallOperands .call evm =
        .ok (⟨callGas, toAddressMasked to, value, inputStart, inputSize, outputStart, outputSize⟩,
          { evm with stack }) := by
      rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output,
        returnData, state, substate, error⟩
      simp only at hst
      subst hst
      exact ⟨_, rfl⟩
    obtain ⟨halted, e, heq⟩ :=
      callStep_of_static_value hp (by rw [hm]; exact hstatic) hvalue hstep
    injection heq with heq
    rw [heq]
    rfl
  | halt => rfl

end EthLib.Execution.Evm.Logic
