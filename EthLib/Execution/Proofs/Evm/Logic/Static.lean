module

public import EthLib.Execution.Proofs.Evm.Logic.Log
public import EthLib.Execution.Proofs.Evm.Logic.Accounts
public import EthLib.Execution.Proofs.Evm.Logic.Create

/-!
# Proofs: a static frame stops at an opcode that writes the state or emits a log

EIP-214 forbids SSTORE, LOG0 to LOG4, SELFDESTRUCT, CREATE, CREATE2 and CALL with a value there.

EIP-1153 forbids TSTORE there and EIP-8565 forbids VOUCH.

In a static frame, a step at SSTORE or LOGn stops the frame; at the others, it halts with an error.

A failed step that aborts the run gives no step at all, so it is not covered here.

Sources: EIP-214, EIP-1014, EIP-1153 and EIP-8565.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 toAddressMasked)

variable {fork : Fork}

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A frame at a counter whose byte decodes to `op` decodes `op` at its own counter. -/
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

/-- A step at a byte that is no opcode at the fork halts the frame with an error. -/
private theorem halts_of_ofByte_eq_none {byte : UInt8} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (undecoded : Op.ofByte fork byte = none) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false ∧ after.error.isSome := by
  cases hs with
  | next _ hstep =>
    obtain ⟨hc, -, -, hpc, -⟩ := hat
    subst hc hpc
    rw [step_of_ofByte_eq_none hlt (by rw [hbyte]; exact undecoded)] at hstep
    cases hstep
  | halt => exact ⟨rfl, rfl⟩

/-- In a static frame, a step at SSTORE stops the frame. -/
theorem running_eq_false_of_sstore_of_isStatic (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) hat
  cases hs with
  | next _ hstep =>
    rw [step_of_instruction hin hdec instruction_sstore (fun _ => rfl)] at hstep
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
    rw [step_of_instruction hin hdec (instruction_log n) (fun _ => rfl)] at hstep
    rcases hls : logStep n.val evm with _ | after'
    · rw [hls] at hstep
      cases hstep
    · exact absurd hls (logStep_ne_ok_of_isStatic (by rw [hat.2.2.1]; exact hstatic))
  | halt => rfl

/-- In a static frame, a step at TSTORE halts the frame with an error. -/
theorem tstore_halts_of_isStatic (hlt : pc < code.size) (hbyte : code[pc] = 0x5d)
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false ∧ after.error.isSome := by
  -- Before Dencun, the byte is no opcode, so the step halts the frame too.
  by_cases hfork : .dencun ≤ fork
  · obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl hfork) hat
    cases hs with
    | next _ hstep =>
      rw [step_of_instruction hin hdec (instruction_tstore hfork) (fun _ => rfl)] at hstep
      rcases hts : tstoreStep evm with _ | after'
      · rw [hts] at hstep
        cases hstep
      · exact absurd hts (tstoreStep_ne_ok_of_isStatic (by rw [hat.2.2.1]; exact hstatic))
    | halt => exact ⟨rfl, rfl⟩
  · exact halts_of_ofByte_eq_none hlt hbyte
      (ofByte_eq_none_of_decode (op := .tstore) rfl hfork) hat hs

/-- In a static frame, a step at VOUCH halts the frame with an error. -/
theorem vouch_halts_of_isStatic (hlt : pc < code.size) (hbyte : code[pc] = 0xa5)
    (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false ∧ after.error.isSome := by
  -- Before Hegotá, the byte is no opcode, so the step halts the frame too.
  by_cases hfork : .hegota ≤ fork
  · obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl hfork) hat
    cases hs with
    | next _ hstep =>
      -- EIP-8141 also rejects VOUCH in a pure context.
      by_cases hpure : evm.message.txEnv.pure = true
      · simp [step, stepWith, hin, hdec, hpure, Op.pureAdmitted, throw, throwThe,
          MonadExceptOf.throw] at hstep
      rw [step_of_instruction hin hdec (instruction_vouch hfork) (by simp [hpure])] at hstep
      rcases hts : vouchStep evm with _ | after'
      · rw [hts] at hstep
        cases hstep
      · exact absurd hts (vouchStep_ne_ok_of_isStatic (by rw [hat.2.2.1]; exact hstatic))
    | halt => exact ⟨rfl, rfl⟩
  · exact halts_of_ofByte_eq_none hlt hbyte
      (ofByte_eq_none_of_decode (op := .vouch) rfl hfork) hat hs

/-- In a static frame, a step at SELFDESTRUCT halts the frame with an error. -/
theorem selfdestruct_halts_of_isStatic (hlt : pc < code.size)
    (hbyte : code[pc] = 0xff) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false ∧ after.error.isSome := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) hat
  cases hs with
  | next _ hstep =>
    rw [step_of_instruction hin hdec instruction_selfdestruct (fun _ => rfl)] at hstep
    rcases hsd : selfdestructStep fork evm with _ | after'
    · rw [hsd] at hstep
      cases hstep
    · rw [hsd] at hstep
      cases hstep
      rcases selfdestructStep_eq_ok hsd with
        ⟨-, rfl⟩ | ⟨_, _, paid, -, hpaid, -, -, ⟨refund, finished⟩ | ⟨error, rfl⟩⟩
      -- With a frame environment before Hegotá, SELFDESTRUCT reverts.
      · exact ⟨rfl, rfl⟩
      · have dynamic := isStatic_eq_false_of_finishSelfdestruct finished
        rw [hpaid.message, hat.2.2.1, hstatic] at dynamic
        cases dynamic
      · exact ⟨rfl, rfl⟩
  | halt => exact ⟨rfl, rfl⟩

/-- In a static frame, a step at an opcode that runs a creation halts the frame with an error. -/
private theorem halts_of_createStep_of_isStatic {kind : CreateKind} {byte : UInt8}
    {op : Op}
    -- The program counter is within the code, and the byte there is `byte`.
    (hlt : pc < code.size) (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes to the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The table of steps that stay in the frame has no entry for the opcode.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- The table of steps that send a message runs a creation for it.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep kind))
    -- The frame is static.
    (hstatic : message.isStatic = true)
    -- A pure frame admits the opcode.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The frame `evm` runs the code at the counter.
    {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    -- The frame `after` is the frame of its next step.
    (hs : Step fork evm after) :
    -- The frame stops, with an error.
    after.running = false ∧ after.error.isSome := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte decoded hat
  cases hs with
  | next _ hstep =>
    rw [step_of_messageInstruction hin hdec hnone hrun
      (by rw [hat.2.2.1]; exact admitted)] at hstep
    exact absurd hstep (createStep_ne_ok_of_isStatic (by rw [hat.2.2.1]; exact hstatic))
  | halt => exact ⟨rfl, rfl⟩

/-- In a static frame, a step at CREATE halts the frame with an error. -/
theorem create_halts_of_isStatic (hlt : pc < code.size)
    (hbyte : code[pc] = 0xf0) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false ∧ after.error.isSome :=
  halts_of_createStep_of_isStatic hlt hbyte
    (ofByte_of_decode (op := .create) rfl (Fork.frontier_le _)) instruction_create
    messageInstruction_create hstatic (fun _ => rfl) hat hs

/-- In a static frame, a step at CREATE2 halts the frame with an error. -/
theorem create2_halts_of_isStatic (hlt : pc < code.size)
    (hbyte : code[pc] = 0xf5) (hstatic : message.isStatic = true) {evm after : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (hs : Step fork evm after) :
    after.running = false ∧ after.error.isSome := by
  -- Before Constantinople, the byte is no opcode, so the step halts the frame too.
  by_cases hfork : .constantinople ≤ fork
  · exact halts_of_createStep_of_isStatic hlt hbyte
      (ofByte_of_decode (op := .create2) rfl hfork) instruction_create2
      (messageInstruction_create2 hfork) hstatic (fun _ => rfl) hat hs
  · exact halts_of_ofByte_eq_none hlt hbyte
      (ofByte_eq_none_of_decode (op := .create2) rfl hfork) hat hs

/-- In a static frame, a step at CALL that sends a value halts the frame with an error. -/
theorem callValue_halts_of_isStatic
    -- The operands of the call, and the stack below them.
    {callGas to value inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The program counter is within the code, and the byte there is CALL.
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    -- The frame is static.
    (hstatic : message.isStatic = true)
    -- The call sends a value.
    (hvalue : value ≠ 0)
    -- A pure frame halts on CALL, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The frame `evm` runs the code at the counter, with the operands on top of its stack.
    {evm after : Evm fork Nat}
    (hat : At code message pc
      (callGas :: to :: value :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
      memory gas state substate returnData evm)
    -- The frame `after` is the frame of its next step.
    (hs : Step fork evm after) :
    -- The frame stops, with an error.
    after.running = false ∧ after.error.isSome := by
  obtain ⟨hin, hdec⟩ := At.decoded hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) hat
  obtain ⟨-, -, hm, -, hst, -⟩ := hat
  cases hs with
  | next _ hstep =>
    rw [step_of_messageInstruction hin hdec instruction_call messageInstruction_call
      (fun h => by rw [hm, hpure] at h; cases h)] at hstep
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
    exact ⟨rfl, rfl⟩
  | halt => exact ⟨rfl, rfl⟩

end EthLib.Execution.Evm.Logic
