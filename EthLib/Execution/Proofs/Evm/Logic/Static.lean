module

public import EthLib.Execution.Proofs.Evm.Logic.Log
public import EthLib.Execution.Proofs.Evm.Logic.Accounts
public import EthLib.Execution.Proofs.Evm.Logic.Create

/-!
# Proofs: a static frame neither changes the state nor emits a log

A message that STATICCALL sends is static.

In a static frame, a step at each opcode below stops the frame.

EIP-214 forbids SSTORE, LOG0 to LOG4, SELFDESTRUCT, CREATE and CALL with a value there.

CREATE2 of EIP-1014 acts as CREATE does, and EIP-1153 forbids TSTORE too.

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

/-- A frame of a code at a byte that decodes to `op` has its counter in the code, at `op`. -/
private theorem At.decoded {byte : UInt8} {op : Op} {evm : Evm fork Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hat : At code message pc stack memory gas state substate returnData evm) :
    ∃ hin : evm.pc < evm.code.size, Op.ofByte fork evm.code[evm.pc] = some op := by
  obtain ⟨hc, -, -, hpc, -⟩ := hat
  subst hc hpc
  exact ⟨hlt, by rw [hbyte]; exact decoded⟩

/-- A byte whose opcode a fork lacks is no opcode at the fork. -/
private theorem ofByte_eq_none_of_decode {byte : UInt8} {op : Op} (h : Op.decode byte = some op)
    (before : ¬op.since ≤ fork) : Op.ofByte fork byte = none := by
  simp [Op.ofByte, h, Option.filter, before]

/-- A step at a byte that is no opcode at the fork stops the frame. -/
private theorem running_eq_false_of_ofByte_eq_none {byte : UInt8} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (undecoded : Op.ofByte fork byte = none) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  cases hs with
  | next _ hstep =>
    obtain ⟨hc, -, -, hpc, -⟩ := hat
    subst hc hpc
    rw [step_of_ofByte_eq_none hlt (by rw [hbyte]; exact undecoded)] at hstep
    cases hstep
  | halt => rfl

/-- In a static frame, a step at SSTORE stops the frame. -/
theorem running_eq_false_of_sstore_of_isStatic (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) hat
  cases hs with
  | next _ hstep =>
    rw [step_of_instruction hin hdec instruction_sstore] at hstep
    rcases hss : sstoreStep evm with _ | after'
    · rw [hss] at hstep
      cases hstep
    · rw [hss] at hstep
      cases hstep
      exact (sstoreStep_halts_of_isStatic (by rw [hat.2.2.1]; exact hstatic) hss).1
  | halt => rfl

/-- In a static frame, a step at LOGn stops the frame. -/
theorem running_eq_false_of_log_of_isStatic {n : Fin 5} {byte : UInt8} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.log n))
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode decoded (Fork.frontier_le _)) hat
  cases hs with
  | next _ hstep =>
    rw [step_of_instruction hin hdec (instruction_log n)] at hstep
    rcases hls : logStep n.val evm with _ | after'
    · rw [hls] at hstep
      cases hstep
    · exact absurd hls (logStep_ne_ok_of_isStatic (by rw [hat.2.2.1]; exact hstatic))
  | halt => rfl

/-- In a static frame, a step at TSTORE stops the frame.

Before Dencun, the byte is no opcode, so the step stops the frame too. -/
theorem running_eq_false_of_tstore_of_isStatic (hlt : pc < code.size) (hbyte : code[pc] = 0x5d)
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  by_cases hfork : .dencun ≤ fork
  · obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl hfork) hat
    cases hs with
    | next _ hstep =>
      rw [step_of_instruction hin hdec (instruction_tstore hfork)] at hstep
      rcases hts : tstoreStep evm with _ | after'
      · rw [hts] at hstep
        cases hstep
      · exact absurd hts (tstoreStep_ne_ok_of_isStatic (by rw [hat.2.2.1]; exact hstatic))
    | halt => rfl
  · exact running_eq_false_of_ofByte_eq_none hlt hbyte
      (ofByte_eq_none_of_decode (op := .tstore) rfl hfork) hat hs

/-- In a static frame, a step at SELFDESTRUCT halts the frame with an error.

Outside a static frame, a step that completes SELFDESTRUCT stops the frame with no error. -/
theorem running_eq_false_and_error_ne_none_of_selfdestruct_of_isStatic (hlt : pc < code.size)
    (hbyte : code[pc] = 0xff) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false ∧ after.error ≠ none := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) hat
  cases hs with
  | next _ hstep =>
    rw [step_of_instruction hin hdec instruction_selfdestruct] at hstep
    rcases hsd : selfdestructStep fork evm with _ | after'
    · rw [hsd] at hstep
      cases hstep
    · rw [hsd] at hstep
      cases hstep
      obtain ⟨_, _, paid, -, hpaid, -, -, ⟨refund, finished⟩ | ⟨error, rfl⟩⟩ :=
        selfdestructStep_eq_ok hsd
      · have dynamic := isStatic_eq_false_of_finishSelfdestruct finished
        rw [hpaid.message, hat.2.2.1, hstatic] at dynamic
        cases dynamic
      · exact ⟨rfl, by simp [exceptionalHalt]⟩
  | halt => exact ⟨rfl, by simp [exceptionalHalt]⟩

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
    (hstatic : message.isStatic = true)
    -- The frame `evm` runs the code at the counter, and `after` is the frame of its next step.
    {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    -- The frame stops.
    after.running = false := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte decoded hat
  cases hs with
  | next _ hstep =>
    rw [step_of_messageInstruction hin hdec hnone hrun] at hstep
    exact absurd hstep (createStep_ne_ok_of_isStatic (by rw [hat.2.2.1]; exact hstatic))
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

/-- In a static frame, a step at CREATE2 stops the frame.

Before Constantinople, the byte is no opcode, so the step stops the frame too. -/
theorem running_eq_false_of_create2_of_isStatic (hlt : pc < code.size)
    (hbyte : code[pc] = 0xf5) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  by_cases hfork : .constantinople ≤ fork
  · exact running_eq_false_of_createStep_of_isStatic hlt hbyte
      (ofByte_of_decode (op := .create2) rfl hfork) instruction_create2
      (messageInstruction_create2 hfork) hstatic hat hs
  · exact running_eq_false_of_ofByte_eq_none hlt hbyte
      (ofByte_eq_none_of_decode (op := .create2) rfl hfork) hat hs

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
    -- The frame `evm` runs the code at the counter, with the operands on top of its stack.
    {evm after : Evm fork Nat}
    (hat : At code message pc
      (callGas :: to :: value :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
      memory gas state substate returnData evm)
    -- The frame `after` is the frame of its next step.
    (hs : Step fork evm after) :
    -- The frame stops.
    after.running = false := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) hat
  obtain ⟨-, -, hm, -, hst, -⟩ := hat
  cases hs with
  | next _ hstep =>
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
