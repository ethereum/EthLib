module

public import EthLib.Execution.Proofs.Evm.Logic.Fault
public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.Evm.OpTables
import EthLib.Execution.Proofs.Evm.Instructions.Errors
import EthLib.Execution.Proofs.Evm.Logic.CallSteps
import EthLib.Execution.Proofs.Evm.Logic.Copy
import EthLib.Execution.Proofs.Evm.Logic.Create
import EthLib.Execution.Proofs.Evm.Logic.Log
import EthLib.Execution.Proofs.Evm.Logic.Rules

/-!
# Proofs: frames that halt by the tables of their opcode

A stack too short for its opcode halts the frame exceptionally, for every opcode at every fork.

So does an immediate byte of DUPN, SWAPN or EXCHANGE that encodes no depth or pair.

A stack overflow, or too little gas for the constant price, halts the frame too.

Those two rules hold for the opcodes of six tables, whose errors never abort the run.

The gas rule also holds for SLOAD and for the opcodes that read the environment or an account.

From Istanbul, at most 2300 gas at SSTORE halts the frame too.

From Berlin, less than 2100 gas at SLOAD of a cold slot halts the frame too.

From Berlin to before Glamsterdam, SSTORE above the stipend but short of its price halts the frame.

So does a creation with less gas than its price before the message.

From Glamsterdam, so does a call with less gas than the price it knows before it reads the callee.

From Berlin to before Glamsterdam, so does a call with no value short of its accesses and memory.

That rule needs the code of the target and any delegate, and the frame keeps their reads.

From Glamsterdam, so does SELFDESTRUCT short of the price it knows before it reads the beneficiary.

So does MLOAD, MSTORE or MSTORE8 short of its price with the growth of memory.

So does KECCAK256, CALLDATACOPY or CODECOPY short of its price with the growth of memory.

From Dencun, so does MCOPY short of that price.

From Byzantium, so does RETURNDATACOPY short of that price.

So does EXTCODECOPY short of the price of its access, its copy and the growth of memory.

So does LOGn, RETURN or REVERT from Byzantium short of its price with the growth of memory.

So does a full stack with gas for the price, at an environment opcode that reads a word.

So does one that reads a number, when the number fits a word.

From Istanbul, so does a full stack at SELFBALANCE with gas for the price.

The halt tactic applies the rules listed above through the stipend check at SSTORE.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (ErrorsMeet Fork U256 toAddressMasked)
open GasCosts (CALL_STIPEND OPCODE_MLOAD_BASE OPCODE_MSTORE_BASE OPCODE_MSTORE8_BASE)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A frame halts exceptionally when its step fails from each frame like it with at most its gas.

A frame like it has its code, message, pc, stack, memory and substate.

Each such step fails on an admitted error that does not abort the run, and the frame halts on it.

The step is monotone in gas, since it also fails from the frame with less gas. -/
theorem At.faultG_of_fails_le_allowed {allowed : EvmError → Prop}
    (fails : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.stack.val = stack → evm.memory = memory → evm.substate = substate → evm.gas ≤ gas →
      ∃ e, allowed e ∧ e.aborts = false ∧ step fork evm = .error e) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, allowed e ∧ Faulted e state substate evm) := by
  apply Triple.of_step
  intro evm hat
  obtain ⟨hcode, -, hm, hpc, hst, hmem, hg, hrun, -, -, hs, hss, -⟩ := hat
  obtain ⟨e, ha, he, hstep⟩ := fails evm hcode hm hpc hst hmem hss (Nat.le_of_eq hg)
  refine ⟨_, ⟨Step.halt hrun hstep he, ?_⟩, rfl, e, ha, rfl, rfl, rfl, rfl, hs, hss⟩
  -- The frame with less gas has the same code, message, pc, stack, memory and substate.
  --
  -- So its step fails too.
  rintro k low rfl
  have hk : low.gas + k = gas := hg
  obtain ⟨e', -, -, hlow⟩ := fails low hcode hm hpc hst hmem hss (by omega)
  exact .inl (.inl ⟨e', hlow⟩)

/-- A frame halts exceptionally when its step fails from each frame like it with at most its gas.

A frame like it has its code, pc and stack.

The error of each such step must not abort the run.

The step is monotone in gas, since it also fails from the frame with less gas. -/
theorem At.faultG_of_fails_le
    (fails : ∀ evm : Evm fork Nat, evm.code = code → evm.pc = pc → evm.stack.val = stack →
      evm.gas ≤ gas → ∃ e, e.aborts = false ∧ step fork evm = .error e) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  At.faultG_of_fails_le_allowed fun evm hcode _ hpc hst _ _ hle =>
    let ⟨e, he, h⟩ := fails evm hcode hpc hst hle
    ⟨e, he, he, h⟩

/-- A frame halts exceptionally when its step fails from each frame with its code, pc and stack.

The error of each such step must not abort the run.

The step is monotone in gas, since it also fails from the frame with less gas. -/
theorem At.faultG_of_fails
    (fails : ∀ evm : Evm fork Nat, evm.code = code → evm.pc = pc → evm.stack.val = stack →
      ∃ e, e.aborts = false ∧ step fork evm = .error e) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  At.faultG_of_fails_le fun evm hcode hpc hst _ => fails evm hcode hpc hst

/-- A stack with fewer words than the opcode takes halts the frame exceptionally.

The opcode takes `takes` words, by its tables and its immediate byte.

The check that fails first depends on the instruction, so the error stays unnamed.

The step is monotone in gas, since it fails with any gas. -/
theorem stack_shortG {byte : UInt8} {op : Op} {takes leaves : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = some (takes, leaves))
    (hlen : stack.length < takes) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  At.faultG_of_fails fun evm hcode hpc hst => by
    subst hcode hpc
    exact step_eq_error_of_length_lt hlt (by rw [hbyte]; exact hop) hwords (by rw [hst]; exact hlen)

/-- A stack with fewer words than the opcode takes halts the frame exceptionally. -/
theorem stack_short {byte : UInt8} {op : Op} {takes leaves : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = some (takes, leaves))
    (hlen : stack.length < takes) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (stack_shortG hlt hbyte hop hwords hlen).toSpec

/-- An immediate byte that encodes no depth or pair halts the frame exceptionally.

Only DUPN, SWAPN and EXCHANGE read their words from the immediate byte, from Glamsterdam.

The step is monotone in gas, since it fails with any gas. -/
theorem immediate_invalidG {byte : UInt8} {op : Op} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = none) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  At.faultG_of_fails fun evm hcode hpc _ => by
    subst hcode hpc
    exact step_eq_error_of_stackWords_eq_none hlt (by rw [hbyte]; exact hop) hwords

/-- An immediate byte that encodes no depth or pair halts the frame exceptionally. -/
theorem immediate_invalid {byte : UInt8} {op : Op} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (hwords : op.stackWords (immediateByte code pc) = none) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (immediate_invalidG hlt hbyte hop hwords).toSpec

/-! ## A stack overflow and too little gas -/

/-- The opcode `op` runs an instruction of one of six tables whose errors halt only the frame.

These are the tables of the stack, control flow, memory, return, transient storage and logs. -/
inductive HaltsOnlyFrame (fork : Fork) (op : Op) : Prop where
  /-- An instruction that touches only the stack, or KECCAK256. -/
  | stackOnly {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
      (h : stackOnlyStep fork op = some run)
  /-- An instruction of control flow. -/
  | controlFlow {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
      (h : controlFlowStep op = some run)
  /-- An instruction of memory and data. -/
  | memoryData {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
      (h : memoryDataStep op = some run)
  /-- RETURN or REVERT. -/
  | returnOp {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
      (h : returnOpStep fork op = some run)
  /-- TLOAD or TSTORE. -/
  | transientStorage {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
      (h : transientStorageStep fork op = some run)
  /-- A log. -/
  | logOp {run : Evm fork Nat → Except EvmError (Evm fork Nat)} (h : logOpStep op = some run)

/-- The instruction of an opcode of these tables moves as the tables say when it succeeds.

Its errors do not abort the run. -/
private theorem HaltsOnlyFrame.run {op : Op} (h : HaltsOnlyFrame fork op) :
    ∃ run, instruction (Meter := Nat) fork op = some run ∧
      (∀ evm, ErrorsMeet (·.aborts = false) (run evm)) ∧
      ∀ {evm after : Evm fork Nat} {takes leaves : Nat},
        op.stackWords (immediateByte evm.code evm.pc) = some (takes, leaves) →
        run evm = .ok after → Moves takes leaves (op.constantGas fork) evm after := by
  cases h with
  | stackOnly h =>
    exact ⟨_, instruction_of_stackOnlyStep h, errorsMeet_stackOnlyStep h,
      fun hw hr => stackOnlyStep_moves h hw hr⟩
  | controlFlow h =>
    refine ⟨_, ?_, errorsMeet_controlFlowStep h, fun hw hr => controlFlowStep_moves h hw hr⟩
    -- No earlier table has the opcode.
    cases op <;> simp only [controlFlowStep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      rfl
  | memoryData h =>
    refine ⟨_, ?_, errorsMeet_memoryDataStep h, fun hw hr => memoryDataStep_moves h hw hr⟩
    cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      rfl
  | returnOp h =>
    refine ⟨_, ?_, errorsMeet_returnOpStep h, fun hw hr => returnOpStep_moves h hw hr⟩
    cases op <;> simp only [returnOpStep, reduceCtorEq] at h <;> (try split at h) <;> cases h <;>
      simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
        HOrElse.hOrElse, OrElse.orElse, Option.orElse, *]
  | transientStorage h =>
    refine ⟨_, ?_, errorsMeet_transientStorageStep h,
      fun hw hr => transientStorageStep_moves h hw hr⟩
    cases op <;> simp only [transientStorageStep, reduceCtorEq] at h <;> split at h <;> cases h <;>
      simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
        environmentStep, accountStep, storageStep, transientStorageStep, HOrElse.hOrElse,
        OrElse.orElse, Option.orElse, *]
  | logOp h =>
    refine ⟨_, ?_, errorsMeet_logOpStep h, fun hw hr => logOpStep_moves h hw hr⟩
    cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at h
    subst h
    rfl

/-- A step fails without aborting when its instruction cannot move and its errors never abort. -/
private theorem step_fails_of_instruction {evm : Evm fork Nat} {op : Op} {takes leaves : Nat}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (hlt : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op)
    (hrun : instruction fork op = some run) (halts : ErrorsMeet (·.aborts = false) (run evm))
    (moves : ∀ {after}, run evm = .ok after → Moves takes leaves (op.constantGas fork) evm after)
    (stuck : ∀ after, ¬Moves takes leaves (op.constantGas fork) evm after) :
    ∃ e, e.aborts = false ∧ step fork evm = .error e := by
  rw [step_of_instruction hlt hop hrun]
  cases h : run evm with
  | ok after => exact absurd (moves h) (stuck after)
  | error e => exact ⟨e, halts e h, rfl⟩

/-- A step of an opcode of these tables that cannot move as they say fails without aborting. -/
private theorem step_fails_of_haltsOnlyFrame {evm : Evm fork Nat} {op : Op} {takes leaves : Nat}
    (hlt : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op)
    (htable : HaltsOnlyFrame fork op)
    (hwords : op.stackWords (immediateByte evm.code evm.pc) = some (takes, leaves))
    (stuck : ∀ after, ¬Moves takes leaves (op.constantGas fork) evm after) :
    ∃ e, e.aborts = false ∧ step fork evm = .error e := by
  obtain ⟨run, hrun, halts, moves⟩ := htable.run
  exact step_fails_of_instruction hlt hop hrun (halts evm) (moves hwords) stuck

/-- A stack that the words of the opcode would overflow halts the frame exceptionally. -/
theorem stack_overflowG {byte : UInt8} {op : Op} {takes leaves : Nat}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode runs an instruction of a table whose errors halt only the frame.
    (htable : HaltsOnlyFrame fork op)
    -- It takes `takes` words and leaves `leaves`, by its tables and its immediate byte.
    (hwords : op.stackWords (immediateByte code pc) = some (takes, leaves))
    -- Taking `takes` words and leaving `leaves` would make the stack longer than `STACK_LIMIT`.
    (hover : STACK_LIMIT + takes < stack.length + leaves) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops: it fails with any gas.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- The error `e` does not abort, and stays unnamed since the check that fails first varies.
      (fun evm => ∃ e, e.aborts = false ∧
        -- The frame halted on `e`, with no output, no gas, and its starting state and substate.
        Faulted e state substate evm) :=
  At.faultG_of_fails fun evm hcode hpc hst => by
    subst hcode hpc
    refine step_fails_of_haltsOnlyFrame hlt (by rw [hbyte]; exact hop) htable hwords
      fun after moved => ?_
    -- The stack after the step would hold more words than a stack can.
    have hmoved := moved.stack
    have hroom := after.stack.property
    rw [hst] at hmoved
    omega

/-- A stack that the words of the opcode would overflow halts the frame exceptionally. -/
theorem stack_overflow {byte : UInt8} {op : Op} {takes leaves : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (htable : HaltsOnlyFrame fork op)
    (hwords : op.stackWords (immediateByte code pc) = some (takes, leaves))
    (hover : STACK_LIMIT + takes < stack.length + leaves) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (stack_overflowG hlt hbyte hop htable hwords hover).toSpec

/-- With one counter, too little gas halts a frame whose opcode cannot abort below its price. -/
private theorem gas_shortG_of_instruction {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- The program counter is inside the code, and the byte there decodes to `op`.
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    -- The instruction of `op` is `run`.
    (hrun : instruction fork op = some run)
    -- Below the price, no error of `run` aborts the run.
    (halts : ∀ evm : Evm fork Nat, GasMeter.gasHeld evm.gas < op.constantGas fork →
      ErrorsMeet (·.aborts = false) (run evm))
    -- When `run` goes on, it moves the stack as the tables say and pays at least the price.
    (moves : ∀ {evm after : Evm fork Nat} {takes leaves : Nat},
      op.stackWords (immediateByte evm.code evm.pc) = some (takes, leaves) →
      run evm = .ok after → Moves takes leaves (op.constantGas fork) evm after)
    -- The frame holds less gas than the price.
    (hgas : gas < op.constantGas fork) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops without an abort.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  At.faultG_of_fails_le fun evm hcode hpc _ hle => by
    subst hcode hpc
    have hop' : Op.ofByte fork evm.code[evm.pc] = some op := by rw [hbyte]; exact hop
    -- An immediate byte that encodes no words halts the frame before any charge.
    cases hw : op.stackWords (immediateByte evm.code evm.pc) with
    | none => exact step_eq_error_of_stackWords_eq_none hlt hop' hw
    | some words =>
      -- Below the price, no error of the instruction aborts the run.
      refine step_fails_of_instruction hlt hop' hrun
        (halts evm (by simp only [GasMeter.gasHeld]; omega)) (moves hw) fun after moved => ?_
      -- A step that goes on pays at least the constant price, which is more than the frame holds.
      have hpaid := moved.gas
      simp only [GasMeter.gasHeld] at hpaid
      omega

/-- Less gas than the constant price of the opcode halts the frame exceptionally.

The opcode runs an instruction of a table whose errors halt only the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem gas_shortG {byte : UInt8} {op : Op} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (hop : Op.ofByte fork byte = some op) (htable : HaltsOnlyFrame fork op)
    (hgas : gas < op.constantGas fork) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- The check that fails first depends on the instruction, so the error stays unnamed.
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  let ⟨_, hrun, halts, moves⟩ := htable.run
  gas_shortG_of_instruction hlt hbyte hop hrun (fun evm _ => halts evm) moves hgas

/-- Less gas than the constant price of the opcode halts the frame exceptionally. -/
theorem gas_short {byte : UInt8} {op : Op} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (hop : Op.ofByte fork byte = some op) (htable : HaltsOnlyFrame fork op)
    (hgas : gas < op.constantGas fork) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (gas_shortG hlt hbyte hop htable hgas).toSpec

/-- An opcode that pushes a value of the message, the transaction or the block runs its entry. -/
private theorem instruction_of_environmentStep {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (htable : environmentStep fork op = some run) : instruction fork op = some run := by
  -- No table before that of the environment gives an instruction to its opcodes.
  cases op <;> simp only [environmentStep, reduceCtorEq] at htable <;>
    (try split at htable) <;> cases htable <;>
    simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse, *]

/-- With the one-counter meter, too little gas at an environment opcode halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem gas_shortG_of_environmentStep {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode pushes a value of the message, the transaction or the block.
    (htable : environmentStep fork op = some run)
    -- The frame holds less gas than the constant price of the opcode.
    (hgas : gas < op.constantGas fork) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- The error `e` does not abort: out of gas, or a stack underflow at BLOCKHASH and BLOBHASH.
      (fun evm => ∃ e, e.aborts = false ∧
        -- The frame halted on `e`, with no output, no gas, and its starting state and substate.
        Faulted e state substate evm) :=
  gas_shortG_of_instruction hlt hbyte hop (instruction_of_environmentStep htable)
    (fun _ => errorsMeet_environmentStep_of_gasHeld_lt htable) (environmentStep_moves htable) hgas

/-- With the one-counter meter, too little gas at an environment opcode halts the frame. -/
theorem gas_short_of_environmentStep {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (htable : environmentStep fork op = some run) (hgas : gas < op.constantGas fork) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (gas_shortG_of_environmentStep hlt hbyte hop htable hgas).toSpec

/-- With the one-counter meter, a charge then a stack overflow fails out of gas below the price. -/
private theorem charge_bind_stackOverflow {gas cost : Nat} :
    ((GasMeter.charge gas cost).bind fun _ => .error .stackOverflow :
      Except EvmError (Evm fork Nat)) =
      .error (if cost ≤ gas then .stackOverflow else .outOfGas) := by
  by_cases hg : cost ≤ gas
  · simp [GasMeter.charge, hg, Nat.not_lt.mpr hg, Except.bind]
  · simp [GasMeter.charge, hg, Nat.lt_of_not_le hg, Except.bind]

/-- A frame that holds the price halts on a stack overflow, when only the gas decides its error.

Each frame at `pc` with that stack runs out of gas below `cost`, and overflows from `cost`. -/
private theorem stack_overflowG_of_step {cost : Nat}
    (hstep : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.stack.val = stack → evm.memory = memory →
      step fork evm = .error (if cost ≤ evm.gas then .stackOverflow else .outOfGas))
    (hgas : cost ≤ gas) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (Faulted .stackOverflow state substate) := by
  apply Triple.of_step
  intro evm hat
  obtain ⟨hcode, -, hm, hpc, hst, hmem, hg, hrun, -, -, hs, hss, -⟩ := hat
  -- With gas for the price, the step fails on a stack overflow.
  have h : step fork evm = .error .stackOverflow := by
    rw [hstep evm hcode hm hpc hst hmem, hg, ite_eq_left hgas]
  refine ⟨_, ⟨Step.halt hrun h rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl, hs, hss⟩
  -- With less gas, the step fails too: on the charge, or on the push.
  rintro k low rfl
  exact .inl (.inl ⟨_, hstep _ hcode hm hpc hst hmem⟩)

/-- On a full stack, an environment opcode that reads a word fails, out of gas below its price. -/
private theorem step_of_environmentStep_full {byte : UInt8} {op : Op} {cost : Nat}
    {value : Evm fork Nat → U256} {evm : Evm fork Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (htable : environmentStep fork op = some (readFrame cost value))
    (hfull : stack.length = STACK_LIMIT) (hcode : evm.code = code) (hpc : evm.pc = pc)
    (hst : evm.stack.val = stack) :
    step fork evm = .error (if cost ≤ evm.gas then .stackOverflow else .outOfGas) := by
  subst hcode hpc
  rw [step_of_instruction hlt (by rw [hbyte]; exact hop) (instruction_of_environmentStep htable),
    readFrame_of_length_eq (by rw [hst]; exact hfull), charge_bind_stackOverflow]
  rfl

/-- With the one-counter meter and gas for the price, a full stack overflows and halts the frame.

The opcode reads the environment, pays its price, then pushes a word that it reads from the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem stack_overflowG_of_environmentStep {byte : UInt8} {op : Op}
    -- The price of the opcode, and the word that it pushes.
    {cost : Nat} {value : Evm fork Nat → U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode pays `cost`, then pushes a word that it reads from the frame.
    (htable : environmentStep fork op = some (readFrame cost value))
    -- The stack is full.
    (hfull : stack.length = STACK_LIMIT)
    -- The frame holds at least the price.
    (hgas : cost ≤ gas) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- It halted on a stack overflow, with no output, no gas, and its starting state and substate.
      (Faulted .stackOverflow state substate) :=
  stack_overflowG_of_step
    (fun _ hcode _ hpc hst _ =>
      step_of_environmentStep_full hlt hbyte hop htable hfull hcode hpc hst) hgas

/-- With the one-counter meter and gas for the price, a full stack overflows and halts the frame. -/
theorem stack_overflow_of_environmentStep {byte : UInt8} {op : Op}
    {cost : Nat} {value : Evm fork Nat → U256} (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (hop : Op.ofByte fork byte = some op)
    (htable : environmentStep fork op = some (readFrame cost value))
    (hfull : stack.length = STACK_LIMIT) (hgas : cost ≤ gas) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (Faulted .stackOverflow state substate) :=
  (stack_overflowG_of_environmentStep hlt hbyte hop htable hfull hgas).toSpec

/-- On a full stack, a read of a number that fits a word fails, out of gas below its price. -/
private theorem step_of_readNumber_full {byte : UInt8} {op : Op} {cost : Nat}
    {value : Evm fork Nat → Nat} {evm : Evm fork Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (htable : environmentStep fork op = some (readNumber cost value)) (hfit : value evm < 2 ^ 256)
    (hfull : stack.length = STACK_LIMIT) (hcode : evm.code = code) (hpc : evm.pc = pc)
    (hst : evm.stack.val = stack) :
    step fork evm = .error (if cost ≤ evm.gas then .stackOverflow else .outOfGas) := by
  subst hcode hpc
  rw [step_of_instruction hlt (by rw [hbyte]; exact hop) (instruction_of_environmentStep htable),
    readNumber_of_lt hfit, readFrame_of_length_eq (by rw [hst]; exact hfull),
    charge_bind_stackOverflow]
  rfl

/-- With the one-counter meter and gas for its price, a full stack at a read of a number overflows.

The number must fit a word.

The frame halts on the overflow, and keeps its starting state and substate.

The step is monotone in gas, since it also fails with less gas. -/
theorem stack_overflowG_of_readNumber {byte : UInt8} {op : Op}
    -- The price of the opcode, and the number that it reads.
    {cost : Nat} {value : Evm fork Nat → Nat}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The instruction of `op` pays `cost` and pushes the number that `value` reads, if it fits.
    (htable : environmentStep fork op = some (readNumber cost value))
    -- The number is less than `2^256` on each frame with the code, message, counter and memory.
    (hfit : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.memory = memory → value evm < 2 ^ 256)
    -- The stack is full.
    (hfull : stack.length = STACK_LIMIT)
    -- The frame holds at least the price.
    (hgas : cost ≤ gas) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- It halted on a stack overflow, with no output, no gas, and its starting state and substate.
      (Faulted .stackOverflow state substate) :=
  stack_overflowG_of_step (fun _ hcode hm hpc hst hmem => step_of_readNumber_full hlt hbyte hop
    htable (hfit _ hcode hm hpc hmem) hfull hcode hpc hst) hgas

/-- With the one-counter meter and gas for its price, a full stack at a read of a number overflows.

The number must fit a word. -/
theorem stack_overflow_of_readNumber {byte : UInt8} {op : Op}
    -- The price of the opcode, and the number that it reads.
    {cost : Nat} {value : Evm fork Nat → Nat}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The instruction of `op` pays `cost` and pushes the number that `value` reads, if it fits.
    (htable : environmentStep fork op = some (readNumber cost value))
    -- The number is less than `2^256` on each frame with the code, message, counter and memory.
    (hfit : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.memory = memory → value evm < 2 ^ 256)
    -- The stack is full.
    (hfull : stack.length = STACK_LIMIT)
    -- The frame holds at least the price.
    (hgas : cost ≤ gas) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc stack memory gas state substate returnData)
      -- It halted on a stack overflow, with no output, no gas, and its starting state and substate.
      (Faulted .stackOverflow state substate) :=
  (stack_overflowG_of_readNumber hlt hbyte hop htable hfit hfull hgas).toSpec

/-- An opcode that reads an account runs its entry. -/
private theorem instruction_of_accountStep {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (htable : accountStep fork op = some run) : instruction fork op = some run := by
  -- No table before that of the accounts gives an instruction to its opcodes.
  cases op <;> simp only [accountStep, reduceCtorEq] at htable <;>
    (try split at htable) <;> cases htable <;>
    simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse, *]

/-- With the one-counter meter, too little gas at an account opcode halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem gas_shortG_of_accountStep {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode reads the balance, the code or the code hash of an account.
    (htable : accountStep fork op = some run)
    -- The frame holds less gas than the constant price of the opcode.
    (hgas : gas < op.constantGas fork) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- The error `e` does not abort: out of gas, or a stack underflow at all but SELFBALANCE.
      (fun evm => ∃ e, e.aborts = false ∧
        -- The frame halted on `e`, with no output, no gas, and its starting state and substate.
        Faulted e state substate evm) :=
  gas_shortG_of_instruction hlt hbyte hop (instruction_of_accountStep htable)
    (fun _ => errorsMeet_accountStep_of_gasHeld_lt htable) (accountStep_moves htable) hgas

/-- With the one-counter meter, too little gas at an account opcode halts the frame. -/
theorem gas_short_of_accountStep {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (htable : accountStep fork op = some run) (hgas : gas < op.constantGas fork) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (gas_shortG_of_accountStep hlt hbyte hop htable hgas).toSpec

/-- From Istanbul, SELFBALANCE on a full stack fails, out of gas below its price. -/
private theorem step_of_selfbalance_full {evm : Evm fork Nat} (hfork : .istanbul ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x47) (hfull : stack.length = STACK_LIMIT)
    (hcode : evm.code = code) (hpc : evm.pc = pc) (hst : evm.stack.val = stack) :
    step fork evm = .error (if 5 ≤ evm.gas then .stackOverflow else .outOfGas) := by
  subst hcode hpc
  rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode (op := .selfbalance) rfl hfork)
      (instruction_of_accountStep (by simp only [accountStep, hfork, ↓reduceIte]; rfl)),
    readFrame_of_length_eq (by simp only [recordAccountRead, hst]; exact hfull),
    charge_bind_stackOverflow]
  -- The read of the account keeps the gas, and the price is 5.
  rfl

/-- With the one-counter meter and gas for its price, a full stack at SELFBALANCE overflows.

The frame halts on the overflow, and keeps its starting state and substate.

The step is monotone in gas, since it also fails with less gas. -/
theorem stack_overflowG_of_selfbalance
    -- The fork is Istanbul or later, which adds SELFBALANCE (EIP-1884).
    (hfork : .istanbul ≤ fork)
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds SELFBALANCE at the program counter.
    (hbyte : code[pc] = 0x47)
    -- The stack is full.
    (hfull : stack.length = STACK_LIMIT)
    -- The frame holds at least the price of 5 (EIP-1884 §Specification).
    (hgas : 5 ≤ gas) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- It halted on a stack overflow, with no output, no gas, and its starting state and substate.
      (Faulted .stackOverflow state substate) :=
  stack_overflowG_of_step
    (fun _ hcode _ hpc hst _ => step_of_selfbalance_full hfork hlt hbyte hfull hcode hpc hst) hgas

/-- With the one-counter meter and gas for its price, a full stack at SELFBALANCE overflows. -/
theorem stack_overflow_of_selfbalance (hfork : .istanbul ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x47) (hfull : stack.length = STACK_LIMIT) (hgas : 5 ≤ gas) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (Faulted .stackOverflow state substate) :=
  (stack_overflowG_of_selfbalance hfork hlt hbyte hfull hgas).toSpec

/-- With the one-counter meter, too little gas at SLOAD halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem gas_shortG_of_sload
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds SLOAD at the program counter.
    (hbyte : code[pc] = 0x54)
    -- The frame holds less gas than the constant price of SLOAD.
    --
    -- That price is 50, 200 from Tangerine Whistle (EIP-150) and 800 from Istanbul (EIP-1884).
    --
    -- From Berlin, it is 100, the price of a warm read (EIP-2929).
    (hgas : gas < Op.constantGas fork .sload) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- The error `e` does not abort: out of gas, or a stack underflow.
      (fun evm => ∃ e, e.aborts = false ∧
        -- The frame halted on `e`, with no output, no gas, and its starting state and substate.
        Faulted e state substate evm) :=
  gas_shortG_of_instruction hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _))
    instruction_sload (fun evm _ => errorsMeet_sloadStep evm) (fun hw hrun => by
      -- SLOAD takes one word and leaves one, whatever its immediate byte.
      cases hw
      exact sloadStep_moves hrun) hgas

/-- With the one-counter meter, too little gas at SLOAD halts the frame. -/
theorem gas_short_of_sload (hlt : pc < code.size) (hbyte : code[pc] = 0x54)
    (hgas : gas < Op.constantGas fork .sload) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (gas_shortG_of_sload hlt hbyte hgas).toSpec

/-- With the one-counter meter, a frame halts out of gas when its step fails out of gas.

The step must fail from every frame with its code, message, pc, stack, memory and substate.

Such a frame can hold any gas up to its own. -/
private theorem At.faultG_outOfGas_of_fails_le
    (fails : ∀ evm : Evm fork Nat, evm.code = code → evm.message = message → evm.pc = pc →
      evm.stack.val = stack → evm.memory = memory → evm.substate = substate → evm.gas ≤ gas →
      step fork evm = .error .outOfGas) :
    SpecG fork (At code message pc stack memory gas state substate returnData)
      (Faulted .outOfGas state substate) :=
  (At.faultG_of_fails_le_allowed (allowed := (· = .outOfGas))
    fun evm hcode hm hpc hst hmem hss hle =>
      ⟨_, rfl, rfl, fails evm hcode hm hpc hst hmem hss hle⟩).consequence (fun _ h => h)
    -- The only admitted error is out of gas.
    fun _ ⟨_, he, h⟩ => he ▸ h

/-- With the one-counter meter, from Berlin, a cold SLOAD below 2100 gas halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem cold_shortG_of_sload
    -- The fork is Berlin or later, where a cold read costs 2100 (EIP-2929 §Parameters).
    --
    -- EIP-8038 §Parameters keeps that price at Glamsterdam.
    (hfork : .berlin ≤ fork)
    -- Take the key on top of the stack and the rest of the stack.
    {key : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds SLOAD at the program counter.
    (hbyte : code[pc] = 0x54)
    -- The slot is cold: the transaction has not accessed it yet (EIP-2929, Storage read changes).
    (hcold : U256.toBeBytes key ∉ substate.accessedStorageKeys.getD message.currentTarget ∅)
    -- The frame holds less than the price of a cold read.
    (hgas : gas < 2100) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (key :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode hm hpc hst _ hss hle => by
    subst hcode hm hpc hss
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_sload]
    -- The charge of 2100 fails, so the step fails.
    have h := sloadStep_of_cold_of_charge_eq_error hfork hst hcold
      -- One counter of gas fails out of gas on a charge above it.
      (ite_eq_left (Nat.lt_of_le_of_lt hle hgas))
    rw [h]
    rfl

/-- With the one-counter meter, from Berlin, a cold SLOAD below 2100 gas halts the frame. -/
theorem cold_short_of_sload (hfork : .berlin ≤ fork) {key : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x54)
    (hcold : U256.toBeBytes key ∉ substate.accessedStorageKeys.getD message.currentTarget ∅)
    (hgas : gas < 2100) :
    Spec fork (At code message pc (key :: rest) memory gas state substate returnData)
      (Faulted .outOfGas state substate) :=
  (cold_shortG_of_sload hfork hlt hbyte hcold hgas).toSpec

/-- With the one-counter meter, from Istanbul, at most 2300 gas halts a frame at SSTORE.

EIP-2200 makes SSTORE fail when it is left with at most the stipend, before it reads the slot.

The step is monotone in gas, since it also fails with less gas. -/
theorem stipend_shortG_of_sstore
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds SSTORE at the program counter.
    (hbyte : code[pc] = 0x55)
    -- The fork is Istanbul or later, where the stipend check of EIP-2200 applies.
    (hfork : .istanbul ≤ fork)
    -- The frame holds at most the stipend, 2300.
    --
    -- That is at least the constant price of SSTORE: 800 from Istanbul, 100 from Berlin (EIP-2929).
    (hgas : gas ≤ CALL_STIPEND) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc stack memory gas state substate returnData)
      -- The error `e` does not abort: out of gas, a stack underflow, or a write in a static frame.
      (fun evm => ∃ e, e.aborts = false ∧
        -- The frame halted on `e`, with no output, no gas, and its starting state and substate.
        Faulted e state substate evm) :=
  At.faultG_of_fails_le fun evm hcode hpc _ hle => by
    subst hcode hpc
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_sstore]
    obtain ⟨e, he, h⟩ :=
      sstoreStep_fails_of_gasLeft_le (evm := evm) hfork (Nat.le_trans hle hgas)
    exact ⟨e, he, by rw [h]; rfl⟩

/-- With the one-counter meter, from Istanbul, at most 2300 gas halts a frame at SSTORE. -/
theorem stipend_short_of_sstore (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (hfork : .istanbul ≤ fork) (hgas : gas ≤ CALL_STIPEND) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (fun evm => ∃ e, e.aborts = false ∧ Faulted e state substate evm) :=
  (stipend_shortG_of_sstore hlt hbyte hfork hgas).toSpec

/-- With the one-counter meter, from Berlin to before Glamsterdam, SSTORE short of its price halts.

The frame holds more than 2300 gas, so it passes the stipend check of EIP-2200.

Before Glamsterdam, the static check comes after the charge, so a static frame halts the same way.

The SSTORE step is monotone in gas. -/
theorem price_shortG_of_sstore
    -- From Berlin, the access adds the slot to the accessed keys (EIP-2929, SSTORE changes).
    (hfork : .berlin ≤ fork)
    -- Before Glamsterdam, a write charges no state gas (EIP-8037).
    --
    -- The static check of EIP-214 also comes after the charge.
    (hglam : fork < .glamsterdam)
    -- Take the key, the new word, the rest of the stack and the access kind.
    {key new : U256} {rest : List U256} {access : AccessKind}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the counter is SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The slot is cold or warm according to the keys accessed so far (EIP-2929, SSTORE changes).
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame passes the stipend check of EIP-2200, Specification.
    (hstipend : CALL_STIPEND < gas)
    -- It holds less than the price, which adds 2100 for a cold slot (EIP-2929, SSTORE changes).
    (hgas : gas < sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access) :
    -- Over steps from frames monotone in gas, the frame halts out of gas, with no output or gas.
    SpecG fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      -- EthLib records the read before the charge and leaves storage unchanged.
      (Faulted .outOfGas (state.recordStorageRead message.currentTarget (U256.toBeBytes key))
        -- Only the accessed keys change in the substate, so the refund stays the same.
        { substate with
          accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key)) }) := by
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  rw [sstoreTotalCost_of_lt hglam] at hgas
  apply At.ruleG hlt hbyte (ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
    instruction_sstore runMono_sstore
  rintro evm ⟨-, -, hm, -, hst, -, hg, -, -, -, hs, hss, -⟩
  subst hm hg hs hss haccess
  have hstack : evm.stack = ⟨key :: new :: rest, hst ▸ evm.stack.property⟩ := Subtype.ext hst
  -- When the charge fails, the step returns a halted frame that keeps the read and the access.
  simp [sstoreStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure, hpre, hist,
    GasMeter.gasLeft, Nat.not_le.mpr hstipend, accessStorageKey, hfork, recordStorageRead,
    keepReads, refillStateGas, GasMeter.refill, chargeGas, GasMeter.charge, hgas,
    EvmError.aborts, exceptionalHalt, GasMeter.exhaust, Faulted]

/-- With the one-counter meter, from Berlin to before Glamsterdam, SSTORE short of its price halts.

The frame holds more than 2300 gas, so it passes the stipend check of EIP-2200.

Before Glamsterdam, the static check comes after the charge, so a static frame halts too. -/
theorem price_short_of_sstore
    -- The fork is from Berlin to before Glamsterdam.
    (hfork : .berlin ≤ fork) (hglam : fork < .glamsterdam)
    -- Take the key, the new word, the rest of the stack and the access kind.
    {key new : U256} {rest : List U256} {access : AccessKind}
    -- The code holds SSTORE at the counter.
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    -- The slot is cold or warm according to the keys accessed so far.
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    -- The frame holds more than the stipend.
    (hstipend : CALL_STIPEND < gas)
    -- It cannot pay the price of the write.
    (hgas : gas < sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access) :
    -- The frame halts out of gas, with no output or gas.
    Spec fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      -- It keeps the read and the access to the slot, and storage and the refund stay the same.
      (Faulted .outOfGas (state.recordStorageRead message.currentTarget (U256.toBeBytes key))
        { substate with
          accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key)) }) :=
  (price_shortG_of_sstore hfork hglam hlt hbyte haccess hstipend hgas).toSpec

/-- With the one-counter meter, a creation short of its price before the message halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_createStep {scheme : CreateScheme} {byte : UInt8} {op : Op}
    -- The operands, and the stack below them.
    {value start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of that creation.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep scheme.kind))
    -- The frame holds less gas than the base price of a creation in the fork and the terms below.
    (hgas : gas < createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code (EIP-1014; YP Appendix G).
        scheme.kind.hashCost size.toNat +
        -- From Shanghai, it also pays 2 gas a word of init code (EIP-3860, Parameters).
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (value :: start :: size :: (scheme.words ++ rest))
        memory gas state substate returnData)
      -- From Glamsterdam a static frame halts on the write, and otherwise the frame is out of gas.
      --
      -- The frame halted with no output, no gas, and its starting state and substate.
      (Faulted (if fork ≥ .glamsterdam ∧ message.isStatic then .writeInStaticContext else .outOfGas)
        state substate) :=
  (At.faultG_of_fails_le_allowed (allowed := (· = if fork ≥ .glamsterdam ∧ message.isStatic then
      .writeInStaticContext else .outOfGas))
    fun evm hcode hm hpc hst hmem _ hle => by
    subst hcode hm hpc hmem
    rw [step_of_messageInstruction hlt (by rw [hbyte]; exact hop) hnone hrun]
    -- The charge fails with the gas of the frame, or with less.
    have h := createStep_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)
    -- Neither error aborts the run.
    refine ⟨_, rfl, by split <;> rfl, by rw [h]⟩).consequence (fun _ h => h)
    -- The only admitted error is the one of the conclusion.
    fun _ ⟨_, he, h⟩ => he ▸ h

/-- With the one-counter meter, a creation short of its price before the message halts the frame. -/
theorem price_short_of_createStep {scheme : CreateScheme} {byte : UInt8} {op : Op}
    -- The operands, and the stack below them.
    {value start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of that creation.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep scheme.kind))
    -- The frame holds less gas than the base price of a creation in the fork and the terms below.
    (hgas : gas < createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code (EIP-1014; YP Appendix G).
        scheme.kind.hashCost size.toNat +
        -- From Shanghai, it also pays 2 gas a word of init code (EIP-3860, Parameters).
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (value :: start :: size :: (scheme.words ++ rest))
        memory gas state substate returnData)
      -- It halts out of gas, or from Glamsterdam on the write in a static frame.
      (Faulted (if fork ≥ .glamsterdam ∧ message.isStatic then .writeInStaticContext else .outOfGas)
        state substate) :=
  (price_shortG_of_createStep hlt hbyte hop hnone hrun hgas).toSpec

/-- From Glamsterdam, a call with less gas than its known price fails before it reads the callee. -/
theorem callStep_eq_error_of_gas_lt {kind : CallKind} {evm : Evm fork Nat}
    -- The operands, and the stack below them.
    {g a v i isz o osz : U256} {rest : List U256}
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- CALL and CALLCODE pop the value `v`, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [v] else []) ++ i :: isz :: o :: osz :: rest))
    -- The frame holds less gas than the prices of the access, the value and the growth of memory.
    (hgas : evm.gas <
        callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callValueCost fork (if kind.sendsValue then v else 0) +
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) :
    -- CALL with a nonzero value in a static frame fails on the write, and otherwise out of gas.
    callStep kind evm = .error (if kind = .call ∧ evm.message.isStatic ∧ v ≠ 0 then
      .writeInStaticContext else .outOfGas) := by
  -- The pops give the operands that the stack holds.
  obtain ⟨after, hp⟩ : ∃ after, popCallOperands kind evm =
      .ok ({ gas := g, address := toAddressMasked a,
             value := if kind.sendsValue then v else 0, inputStart := i, inputSize := isz,
             outputStart := o, outputSize := osz }, after) := by
    rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
      state, substate, error⟩
    simp only at hst
    subst hst
    cases kind <;> exact ⟨_, rfl⟩
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  refine (callStep_eq_error_iff (by split <;> rfl)).mpr (.inr ⟨_, after, hp, ?_⟩)
  by_cases hS : kind = .call ∧ evm.message.isStatic = true ∧ v ≠ 0
  -- CALL with a nonzero value in a static frame fails right after its pops.
  · exact .inl ⟨hfork, hS.1, hS.2.1,
      by simpa only [hS.1, CallKind.sendsValue, ↓reduceIte] using hS.2.2, ite_eq_left hS⟩
  -- Any other call fails on the check of its known price.
  · refine .inr ⟨fun h => hS ⟨h.1, h.2.1,
      by simpa only [h.1, CallKind.sendsValue, ↓reduceIte] using h.2.2⟩, hfork, ?_, ite_eq_right hS⟩
    rw [accessAddress_fst hberlin]
    exact hgas

/-- With the one-counter meter, from Glamsterdam a call short of its known price halts the frame.

CALL with a nonzero value in a static frame halts on the write first.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_callStep {kind : CallKind} {byte : UInt8} {op : Op}
    -- The operands, and the stack below them.
    {g a v i isz o osz : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of that call.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The fork is Glamsterdam or later, which checks the price first (EIP-7928, Gas Validation).
    (hfork : .glamsterdam ≤ fork)
    -- The frame holds less gas than the price of the access to the address, cold or warm.
    (hgas : gas < callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
        -- It adds the price of the value, which DELEGATECALL and STATICCALL do not send.
        callValueCost fork (if kind.sendsValue then v else 0) +
      -- It adds the growth of memory.
      (extendMemory memory.size [(i, isz), (o, osz)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc
        -- CALL and CALLCODE pop the value `v`, and DELEGATECALL and STATICCALL pop none.
        (g :: a :: ((if kind.sendsValue then [v] else []) ++ i :: isz :: o :: osz :: rest))
        memory gas state substate returnData)
      -- CALL with a nonzero value in a static frame halts on the write, and otherwise out of gas.
      --
      -- The frame halted with no output, no gas, and its starting state and substate.
      (Faulted
        (if kind = .call ∧ message.isStatic ∧ v ≠ 0 then .writeInStaticContext else .outOfGas)
        state substate) :=
  (At.faultG_of_fails_le_allowed (allowed := (· = if kind = .call ∧ message.isStatic ∧ v ≠ 0 then
      .writeInStaticContext else .outOfGas))
    fun evm hcode hm hpc hst hmem hss hle => by
    subst hcode hm hpc hmem hss
    rw [step_of_messageInstruction hlt (by rw [hbyte]; exact hop) hnone hrun]
    -- The check fails with the gas of the frame, or with less.
    have h := callStep_eq_error_of_gas_lt hfork hst (Nat.lt_of_le_of_lt hle hgas)
    -- Neither error aborts the run.
    refine ⟨_, rfl, by split <;> rfl, by rw [h]⟩).consequence (fun _ h => h)
    -- The only admitted error is the one of the conclusion.
    fun _ ⟨_, he, h⟩ => he ▸ h

/-- With the one-counter meter, from Glamsterdam a call short of its known price halts the frame. -/
theorem price_short_of_callStep {kind : CallKind} {byte : UInt8} {op : Op}
    -- The operands, and the stack below them.
    {g a v i isz o osz : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of that call.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The fork is Glamsterdam or later, which checks the price first (EIP-7928, Gas Validation).
    (hfork : .glamsterdam ≤ fork)
    -- The frame holds less gas than the price of the access to the address, cold or warm.
    (hgas : gas < callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
        -- It adds the price of the value, which DELEGATECALL and STATICCALL do not send.
        callValueCost fork (if kind.sendsValue then v else 0) +
      -- It adds the growth of memory.
      (extendMemory memory.size [(i, isz), (o, osz)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc
        (g :: a :: ((if kind.sendsValue then [v] else []) ++ i :: isz :: o :: osz :: rest))
        memory gas state substate returnData)
      -- It halts on the write of CALL with a nonzero value in a static frame, else out of gas.
      (Faulted
        (if kind = .call ∧ message.isStatic ∧ v ≠ 0 then .writeInStaticContext else .outOfGas)
        state substate) :=
  (price_shortG_of_callStep hlt hbyte hop hnone hrun hfork hgas).toSpec

/-- With the one-counter meter, from Berlin to before Glamsterdam, a call with no value halts.

It halts below the price of its accesses and memory, after it reads its target and route. -/
theorem price_shortG_of_callStep_of_routes {kind : CallKind} {byte : UInt8} {op : Op}
    -- The operands, the remaining stack, the target code and its route.
    {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray} {route : Route}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of a call of the given kind.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- From Berlin the target access is cold or warm (EIP-2929 §Specification).
    (hfork : .berlin ≤ fork)
    -- Before Glamsterdam the call checks its gas after the reads.
    (hpre : fork < .glamsterdam)
    -- The state holds the code of the target.
    (hcode : state.getCode (state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The route gives the code of the delegate, if any (EIP-7702 §Delegation Indicator).
    (hroute : Routes fork state calleeCode route)
    -- A route through a delegate runs no precompile over the delegation at the address.
    (follow : route.isSome →
      precompileOverDelegation message.txEnv (toAddressMasked a) = false)
    -- The gas falls short of the price before the call passes on gas.
    (hgas : gas < callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
      -- It adds the delegate access, priced once the target is accessed (EIP-7702 §Gas Costs).
      routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route +
      -- Memory must cover both ranges (Yellow Paper Appendix H.1).
      (extendMemory memory.size [(i, isz), (o, osz)]).cost) :
    -- CALL and CALLCODE take a zero value, and DELEGATECALL and STATICCALL take no value.
    SpecG fork (At code message pc
        (g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
        memory gas state substate returnData)
      -- The halted frame keeps the reads and accesses of the target and any delegate.
      (Faulted .outOfGas (routeState (state.recordAccountRead (toAddressMasked a)) route)
        (routeSub { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked a) } route)) := by
  apply Triple.of_step
  rintro evm ⟨hc, -, hm, hpc, hst, hmem, hg, running, -, -, hs, hss, -⟩
  subst hc hm hpc hmem hg hs hss
  have decoded : Op.ofByte fork evm.code[evm.pc] = some op := by rw [hbyte]; exact hop
  -- The step returns the halted frame with its reads, so the logic takes a next step.
  obtain ⟨_, _, halt⟩ := callStep_halts_of_routes hfork hpre hst hcode hroute follow hgas
  have hstep := (step_of_messageInstruction (evm := evm) hlt decoded hnone hrun).trans halt
  refine ⟨_, ⟨Step.next running hstep, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Less gas leaves the route and its price unchanged, so the call still fails.
  rintro k low rfl
  rw [step_of_messageInstruction (evm := low) hlt decoded hnone hrun]
  exact .inl (callStep_fails_of_routes hfork hst hcode hroute follow
    (Nat.lt_of_le_of_lt (Nat.le_add_right low.gas k) hgas))

/-- From Berlin to before Glamsterdam, a call with no value halts below its accesses and memory. -/
theorem price_short_of_callStep_of_routes {kind : CallKind} {byte : UInt8} {op : Op}
    -- The operands, the remaining stack, the target code and its route.
    {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray} {route : Route}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (hop : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of a call of the given kind.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- From Berlin the target access is cold or warm (EIP-2929 §Specification).
    (hfork : .berlin ≤ fork)
    -- Before Glamsterdam the call checks its gas after the reads.
    (hpre : fork < .glamsterdam)
    -- The state holds the code of the target.
    (hcode : state.getCode (state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The route gives the code of the delegate, if any (EIP-7702 §Delegation Indicator).
    (hroute : Routes fork state calleeCode route)
    -- A route through a delegate runs no precompile over the delegation at the address.
    (follow : route.isSome →
      precompileOverDelegation message.txEnv (toAddressMasked a) = false)
    -- The gas falls short of the price before the call passes on gas.
    (hgas : gas < callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
      -- It adds the delegate access, priced once the target is accessed (EIP-7702 §Gas Costs).
      routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route +
      -- Memory must cover both ranges (Yellow Paper Appendix H.1).
      (extendMemory memory.size [(i, isz), (o, osz)]).cost) :
    -- CALL and CALLCODE take a zero value, and DELEGATECALL and STATICCALL take no value.
    Spec fork (At code message pc
        (g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
        memory gas state substate returnData)
      -- The halted frame keeps the reads and accesses of the target and any delegate.
      (Faulted .outOfGas (routeState (state.recordAccountRead (toAddressMasked a)) route)
        (routeSub { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked a) } route)) :=
  (price_shortG_of_callStep_of_routes hlt hbyte hop hnone hrun hfork hpre hcode hroute follow
    hgas).toSpec

/-- From Glamsterdam, SELFDESTRUCT with less gas than its known price fails.

It fails before it reads the beneficiary. -/
theorem selfdestructStep_eq_error_of_gas_lt {evm : Evm fork Nat} {b : U256} {rest : List U256}
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The stack holds the beneficiary `b` on top of `rest`.
    (hst : evm.stack.val = b :: rest)
    -- The frame holds less gas than the price for a beneficiary that gets no new account.
    (hgas : evm.gas < selfdestructCost fork
      (AccessKind.of (toAddressMasked b) evm.substate.accessedAddresses) false) :
    -- A static frame fails on the write, and any other out of gas.
    selfdestructStep fork evm =
      .error (if evm.message.isStatic then .writeInStaticContext else .outOfGas) := by
  cases hs : evm.message.isStatic
  -- Any other frame fails on the check of the price, before the read of the beneficiary.
  · -- The stack below the beneficiary is a stack too.
    have hrest : rest.length ≤ STACK_LIMIT := by
      have := hst ▸ evm.stack.property
      simp only [List.length_cons] at this
      omega
    refine selfdestructStep_eq_error_of_gasLeft_lt evm b ⟨rest, hrest⟩ hst hfork hs ?_
    -- The access keeps the gas, and its kind is that of the starting substate.
    obtain ⟨_, hacc⟩ := accessAddress_snd { evm with stack := ⟨rest, hrest⟩ } (toAddressMasked b)
    dsimp only
    rw [accessAddress_fst (Nat.le_trans (by decide) hfork), hacc]
    exact hgas
  -- A static frame fails before the pop.
  · exact selfdestructStep_eq_error_of_isStatic evm hfork hs

/-- With the one-counter meter, from Glamsterdam SELFDESTRUCT short of its price halts the frame.

The price is the one that it checks before it reads the beneficiary.

A static frame halts on the write first.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_selfdestruct {b : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds SELFDESTRUCT at the program counter.
    (hbyte : code[pc] = 0xff)
    -- The fork is Glamsterdam or later, which checks the price first (EIP-7928, Gas Validation).
    (hfork : .glamsterdam ≤ fork)
    -- The frame holds less gas than the price for a beneficiary that gets no new account.
    (hgas : gas < selfdestructCost fork
      (AccessKind.of (toAddressMasked b) substate.accessedAddresses) false) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (b :: rest) memory gas state substate returnData)
      -- A static frame halts on the write, and any other out of gas.
      --
      -- The frame halted with no output, no gas, and its starting state and substate.
      (Faulted (if message.isStatic then .writeInStaticContext else .outOfGas) state substate) :=
  (At.faultG_of_fails_le_allowed
      (allowed := (· = if message.isStatic then .writeInStaticContext else .outOfGas))
    fun evm hcode hm hpc hst _ hss hle => by
    subst hcode hm hpc hss
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      rfl]
    -- The check fails with the gas of the frame, or with less.
    have h := selfdestructStep_eq_error_of_gas_lt hfork hst (Nat.lt_of_le_of_lt hle hgas)
    -- Neither error aborts the run.
    refine ⟨_, rfl, by split <;> rfl, by rw [h]; rfl⟩).consequence (fun _ h => h)
    -- The only admitted error is the one of the conclusion.
    fun _ ⟨_, he, h⟩ => he ▸ h

/-- With the one-counter meter, from Glamsterdam SELFDESTRUCT short of its price halts the frame. -/
theorem price_short_of_selfdestruct {b : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds SELFDESTRUCT at the program counter.
    (hbyte : code[pc] = 0xff)
    -- The fork is Glamsterdam or later, which checks the price first (EIP-7928, Gas Validation).
    (hfork : .glamsterdam ≤ fork)
    -- The frame holds less gas than the price for a beneficiary that gets no new account.
    (hgas : gas < selfdestructCost fork
      (AccessKind.of (toAddressMasked b) substate.accessedAddresses) false) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (b :: rest) memory gas state substate returnData)
      -- A static frame halts on the write, and any other out of gas.
      --
      -- The frame halted with no output, no gas, and its starting state and substate.
      (Faulted (if message.isStatic then .writeInStaticContext else .outOfGas) state substate) :=
  (price_shortG_of_selfdestruct hlt hbyte hfork hgas).toSpec

/-- MLOAD with less gas than its price with the growth of memory fails out of gas.

The price is `G_verylow` of 3 (Yellow Paper Appendix G) plus `C_mem` of the growth (Appendix H.1).

It fails on the charge, before memory grows. -/
theorem mloadStep_eq_error_of_gas_lt {evm : Evm fork Nat} {start : U256} {rest : List U256}
    -- The stack holds the offset on top of `rest`.
    (hst : evm.stack.val = start :: rest)
    -- The frame holds less gas than 3 plus the price of the growth of memory to cover the word.
    (hgas : evm.gas < 3 + (extendMemory evm.memory.size [(start, 32)]).cost) :
    -- The step fails out of gas.
    mloadStep evm = .error .outOfGas := by
  have hcost : OPCODE_MLOAD_BASE = 3 := rfl
  rw [mloadStep_cons hst]
  dsimp only
  rw [hcost]
  simp only [GasMeter.charge, hgas, ↓reduceIte]
  rfl

/-- MSTORE with less gas than its price with the growth of memory fails out of gas.

The price is `G_verylow` of 3 (Yellow Paper Appendix G) plus `C_mem` of the growth (Appendix H.1).

It fails on the charge, before memory grows. -/
theorem mstoreStep_eq_error_of_gas_lt {evm : Evm fork Nat} {start value : U256}
    {rest : List U256}
    -- The stack holds the offset, then the value, on top of `rest`.
    (hst : evm.stack.val = start :: value :: rest)
    -- The frame holds less gas than 3 plus the price of the growth of memory to cover the word.
    (hgas : evm.gas < 3 + (extendMemory evm.memory.size [(start, 32)]).cost) :
    -- The step fails out of gas.
    mstoreStep evm = .error .outOfGas := by
  have hcost : OPCODE_MSTORE_BASE = 3 := rfl
  rw [mstoreStep_cons hst]
  dsimp only
  rw [hcost]
  simp only [GasMeter.charge, hgas, ↓reduceIte]
  rfl

/-- MSTORE8 with less gas than its price with the growth of memory fails out of gas.

The price is `G_verylow` of 3 (Yellow Paper Appendix G) plus `C_mem` of the growth (Appendix H.1).

It fails on the charge, before memory grows. -/
theorem mstore8Step_eq_error_of_gas_lt {evm : Evm fork Nat} {start value : U256}
    {rest : List U256}
    -- The stack holds the offset, then the value, on top of `rest`.
    (hst : evm.stack.val = start :: value :: rest)
    -- The frame holds less gas than 3 plus the price of the growth of memory to hold the byte.
    (hgas : evm.gas < 3 + (extendMemory evm.memory.size [(start, 1)]).cost) :
    -- The step fails out of gas.
    mstore8Step evm = .error .outOfGas := by
  have hcost : OPCODE_MSTORE8_BASE = 3 := rfl
  rw [mstore8Step_cons hst]
  dsimp only
  rw [hcost]
  simp only [GasMeter.charge, hgas, ↓reduceIte]
  rfl

/-- With the one-counter meter, MLOAD short of its price with memory growth halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_mload {start : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MLOAD at the program counter.
    (hbyte : code[pc] = 0x51)
    -- The frame holds less gas than 3 plus the price of the growth of memory to cover the word.
    (hgas : gas < 3 + (extendMemory memory.size [(start, 32)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_mload, mloadStep_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, MLOAD short of its price with memory growth halts the frame. -/
theorem price_short_of_mload {start : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MLOAD at the program counter.
    (hbyte : code[pc] = 0x51)
    -- The frame holds less gas than 3 plus the price of the growth of memory to cover the word.
    (hgas : gas < 3 + (extendMemory memory.size [(start, 32)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_mload hlt hbyte hgas).toSpec

/-- With the one-counter meter, MSTORE short of its price with memory growth halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_mstore {start value : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MSTORE at the program counter.
    (hbyte : code[pc] = 0x52)
    -- The frame holds less gas than 3 plus the price of the growth of memory to cover the word.
    (hgas : gas < 3 + (extendMemory memory.size [(start, 32)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_mstore, mstoreStep_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, MSTORE short of its price with memory growth halts the frame. -/
theorem price_short_of_mstore {start value : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MSTORE at the program counter.
    (hbyte : code[pc] = 0x52)
    -- The frame holds less gas than 3 plus the price of the growth of memory to cover the word.
    (hgas : gas < 3 + (extendMemory memory.size [(start, 32)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_mstore hlt hbyte hgas).toSpec

/-- With the one-counter meter, MSTORE8 short of its price with memory growth halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_mstore8 {start value : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MSTORE8 at the program counter.
    (hbyte : code[pc] = 0x53)
    -- The frame holds less gas than 3 plus the price of the growth of memory to hold the byte.
    (hgas : gas < 3 + (extendMemory memory.size [(start, 1)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_mstore8, mstore8Step_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, MSTORE8 short of its price with memory growth halts the frame. -/
theorem price_short_of_mstore8 {start value : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MSTORE8 at the program counter.
    (hbyte : code[pc] = 0x53)
    -- The frame holds less gas than 3 plus the price of the growth of memory to hold the byte.
    (hgas : gas < 3 + (extendMemory memory.size [(start, 1)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: value :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_mstore8 hlt hbyte hgas).toSpec

/-- KECCAK256 with less gas than its price with the growth of memory fails out of gas.

The price is `G_keccak256` of 30 plus `G_keccak256word` of 6 a word (Yellow Paper Appendix G).

It adds `C_mem` of the growth (Yellow Paper Appendix H.1).

It fails on the charge, before memory grows. -/
theorem keccak256Step_eq_error_of_gas_lt {evm : Evm fork Nat} {start size : U256}
    {rest : List U256}
    -- The stack holds the start, then the size, on top of `rest`.
    (hst : evm.stack.val = start :: size :: rest)
    -- The frame holds less gas than the price of the hash plus the price of the growth of memory.
    (hgas : evm.gas < keccak256Cost size + (extendMemory evm.memory.size [(start, size)]).cost) :
    -- The step fails out of gas.
    keccak256Step evm = .error .outOfGas := by
  rw [keccak256Step_cons hst]
  simp only [GasMeter.charge, hgas, ↓reduceIte]
  rfl

/-- A copy to memory with less gas than its price with the growth of memory fails out of gas.

The price is `base` plus `G_copy` of 3 a word of the size (Yellow Paper Appendix G).

It adds `C_mem` of the growth (Yellow Paper Appendix H.1).

It fails on the charge, before memory grows. -/
theorem copyToMemory_eq_error_of_gas_lt {base : Nat} {data : ByteArray} {evm : Evm fork Nat}
    {start offset size : U256} {rest : List U256}
    -- The stack holds the start in memory, the offset in the source and the size, on top of `rest`.
    (hst : evm.stack.val = start :: offset :: size :: rest)
    -- The frame holds less gas than `base` plus 3 a word of the size plus the growth of memory.
    (hgas : evm.gas < base + 3 * wordCount size.toNat +
      (extendMemory evm.memory.size [(start, size)]).cost) :
    -- The step fails out of gas.
    copyToMemory base data evm = .error .outOfGas := by
  have hword : GasCosts.OPCODE_COPY_PER_WORD = 3 := rfl
  rw [copyToMemory_cons hst]
  dsimp only
  rw [hword]
  simp only [GasMeter.charge, hgas, ↓reduceIte]
  rfl

/-- With the one-counter meter, KECCAK256 short of its price with memory growth halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_keccak256 {start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds KECCAK256 at the program counter.
    (hbyte : code[pc] = 0x20)
    -- The frame holds less gas than the price of the hash plus the price of the growth of memory.
    (hgas : gas < keccak256Cost size + (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_keccak256, keccak256Step_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, KECCAK256 short of its price with memory growth halts the frame. -/
theorem price_short_of_keccak256 {start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds KECCAK256 at the program counter.
    (hbyte : code[pc] = 0x20)
    -- The frame holds less gas than the price of the hash plus the price of the growth of memory.
    (hgas : gas < keccak256Cost size + (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_keccak256 hlt hbyte hgas).toSpec

/-- With the one-counter meter, CALLDATACOPY short of its price with memory growth halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_calldatacopy {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds CALLDATACOPY at the program counter.
    (hbyte : code[pc] = 0x37)
    -- The frame holds less gas than 3 plus 3 a word of the size plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_calldatacopy,
      copyToMemory_eq_error_of_gas_lt (base := GasCosts.OPCODE_CALLDATACOPY_BASE) hst
        (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, CALLDATACOPY short of its price with memory growth halts the frame.
-/
theorem price_short_of_calldatacopy {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds CALLDATACOPY at the program counter.
    (hbyte : code[pc] = 0x37)
    -- The frame holds less gas than 3 plus 3 a word of the size plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_calldatacopy hlt hbyte hgas).toSpec

/-- With the one-counter meter, CODECOPY short of its price with memory growth halts the frame.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_codecopy {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds CODECOPY at the program counter.
    (hbyte : code[pc] = 0x39)
    -- The frame holds less gas than 3 plus 3 a word of the size plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_codecopy,
      copyToMemory_eq_error_of_gas_lt (base := GasCosts.OPCODE_CODECOPY_BASE) hst
        (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, CODECOPY short of its price with memory growth halts the frame. -/
theorem price_short_of_codecopy {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds CODECOPY at the program counter.
    (hbyte : code[pc] = 0x39)
    -- The frame holds less gas than 3 plus 3 a word of the size plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_codecopy hlt hbyte hgas).toSpec

/-- MCOPY with less gas than its price with the growth of memory fails out of gas.

The price is `G_verylow` of 3 plus `G_copy` of 3 a word of the length (Yellow Paper Appendix G).

It adds `C_mem` of the growth (Yellow Paper Appendix H.1) for both ranges (EIP-5656 §Semantics).

It fails on the charge, before memory grows. -/
theorem mcopyStep_eq_error_of_gas_lt {evm : Evm fork Nat} {destination source length : U256}
    {rest : List U256}
    -- The stack holds the destination, the source and the length, on top of `rest`.
    (hst : evm.stack.val = destination :: source :: length :: rest)
    -- The frame holds less gas than 3 plus 3 a word of the length plus the growth of memory.
    --
    -- EIP-5656 §Gas costs sets that price.
    (hgas : evm.gas < 3 + 3 * wordCount length.toNat +
      (extendMemory evm.memory.size [(source, length), (destination, length)]).cost) :
    -- The step fails out of gas.
    mcopyStep evm = .error .outOfGas := by
  have hcost : GasCosts.OPCODE_MCOPY_BASE = 3 := rfl
  have hword : GasCosts.OPCODE_COPY_PER_WORD = 3 := rfl
  rw [mcopyStep_cons hst]
  dsimp only
  rw [hcost, hword]
  simp only [GasMeter.charge, hgas, ↓reduceIte]
  rfl

/-- RETURNDATACOPY with less gas than its price with the growth of memory fails out of gas.

The price is `G_verylow` of 3 plus `G_copy` of 3 a word of the size (Yellow Paper Appendix G).

It adds `C_mem` of the growth to cover the range (Yellow Paper Appendix H.1).

It fails out of gas also for a range past the return data. -/
theorem returndatacopyStep_eq_error_of_gas_lt {evm : Evm fork Nat} {start offset size : U256}
    {rest : List U256}
    -- The stack holds the start, the offset and the size of the copy, on top of `rest`.
    (hst : evm.stack.val = start :: offset :: size :: rest)
    -- The frame holds less gas than 3 plus 3 a word of the size plus the growth of memory.
    --
    -- EIP-211 §Specification sets the copy price, as for CALLDATACOPY.
    (hgas : evm.gas < 3 + 3 * wordCount size.toNat +
      (extendMemory evm.memory.size [(start, size)]).cost) :
    -- The step fails out of gas.
    returndatacopyStep evm = .error .outOfGas := by
  have hstack : evm.stack = ⟨start :: offset :: size :: rest, hst ▸ evm.stack.property⟩ :=
    Subtype.ext hst
  have hcost : GasCosts.OPCODE_RETURNDATACOPY_BASE = 3 := rfl
  have hword : GasCosts.OPCODE_RETURNDATACOPY_PER_WORD = 3 := rfl
  -- The charge comes before the check of the range against the return data, and it fails.
  --
  -- Past the return data, the Yellow Paper halts by `Z` (§9.4.2) whatever the gas.
  have hc : GasMeter.charge evm.gas (GasCosts.OPCODE_RETURNDATACOPY_BASE +
      GasCosts.OPCODE_RETURNDATACOPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost) = .error .outOfGas := by
    rw [hcost, hword]
    simp only [GasMeter.charge, hgas, ↓reduceIte]
  simp only [returndatacopyStep, popWord, chargeGas, advance, hstack, Stack.pop]
  simp [hc, bind, Except.bind, pure, Except.pure]

/-- From Dencun, with the one-counter meter, MCOPY short of its price halts the frame.

The price includes memory growth for both ranges.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_mcopy
    -- The fork is Dencun or later, where EIP-5656 adds MCOPY.
    (hfork : .dencun ≤ fork)
    -- The destination, the source and the length, and the stack below them.
    {destination source length : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MCOPY at the program counter.
    (hbyte : code[pc] = 0x5e)
    -- The frame holds less gas than 3 plus 3 a word of the length plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount length.toNat +
      (extendMemory memory.size [(source, length), (destination, length)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (destination :: source :: length :: rest) memory gas state
        substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl hfork)
      instruction_mcopy, mcopyStep_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- From Dencun, with the one-counter meter, MCOPY short of its price halts the frame.

The price includes memory growth for both ranges. -/
theorem price_short_of_mcopy
    -- The fork is Dencun or later, where EIP-5656 adds MCOPY.
    (hfork : .dencun ≤ fork)
    -- The destination, the source and the length, and the stack below them.
    {destination source length : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds MCOPY at the program counter.
    (hbyte : code[pc] = 0x5e)
    -- The frame holds less gas than 3 plus 3 a word of the length plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount length.toNat +
      (extendMemory memory.size [(source, length), (destination, length)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (destination :: source :: length :: rest) memory gas state
        substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_mcopy hfork hlt hbyte hgas).toSpec

/-- From Byzantium, with the one-counter meter, RETURNDATACOPY short of its price halts the frame.

The price includes memory growth.

The range may end past the return data.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_returndatacopy
    -- The fork is Byzantium or later, where EIP-211 adds RETURNDATACOPY.
    (hfork : .byzantium ≤ fork)
    -- The offset in memory, the offset in the return data, the size, and the stack below them.
    {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds RETURNDATACOPY at the program counter.
    (hbyte : code[pc] = 0x3e)
    -- The frame holds less gas than 3 plus 3 a word of the size plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl hfork)
      instruction_returndatacopy,
      returndatacopyStep_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- From Byzantium, with the one-counter meter, RETURNDATACOPY short of its price halts the frame.

The price includes memory growth.

The range may end past the return data. -/
theorem price_short_of_returndatacopy
    -- The fork is Byzantium or later, where EIP-211 adds RETURNDATACOPY.
    (hfork : .byzantium ≤ fork)
    -- The offset in memory, the offset in the return data, the size, and the stack below them.
    {start offset size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds RETURNDATACOPY at the program counter.
    (hbyte : code[pc] = 0x3e)
    -- The frame holds less gas than 3 plus 3 a word of the size plus the growth of memory.
    (hgas : gas < 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_returndatacopy hfork hlt hbyte hgas).toSpec

/-- With the one-counter meter, EXTCODECOPY fails out of gas exactly below its price. -/
theorem extcodecopyStep_eq_outOfGas_iff
    -- Take a frame with one gas counter, the four operands and the rest of the stack.
    {evm : Evm fork Nat} {word start offset size : U256} {rest : List U256} {access : AccessKind}
    -- The stack holds the address word, memory offset, code offset and byte count.
    (hst : evm.stack.val = word :: start :: offset :: size :: rest)
    -- The access is cold if the low 160 bits of the word are outside the accessed set.
    (haccess : AccessKind.of (toAddressMasked word) evm.substate.accessedAddresses = access) :
    -- The step fails out of gas exactly when the gas is below the price (Yellow Paper §9.4.2).
    extcodecopyStep evm = .error .outOfGas ↔
      -- The price adds the access, 3 gas a word and memory growth (Yellow Paper Appendices G, H.1).
      evm.gas < externalBaseCost fork access + 3 * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost := by
  have hstack : evm.stack =
      ⟨word :: start :: offset :: size :: rest, hst ▸ evm.stack.property⟩ := Subtype.ext hst
  have hword : GasCosts.OPCODE_COPY_PER_WORD = 3 := rfl
  -- Before Berlin the step prices the access as warm, but the price ignores the kind of access.
  have hprice : ∀ e : Evm fork Nat,
      externalBaseCost fork (accessAddress e (toAddressMasked word)).1 =
        externalBaseCost fork
          (AccessKind.of (toAddressMasked word) e.substate.accessedAddresses) := by
    intro e
    by_cases hb : .berlin ≤ fork
    · rw [accessAddress_fst hb]
    · have hg : ¬fork ≥ .glamsterdam := fun h => hb (Nat.le_trans (by decide) h)
      simp [externalBaseCost, hb, hg]
  -- The four pops and the access leave the gas and memory unchanged.
  simp only [extcodecopyStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure,
    chargeGasAndMemory, chargeGas, gas_accessAddress, memory_accessAddress, hprice, haccess, hword,
    GasMeter.charge]
  -- After a successful charge, a failed lookup gives a state error.
  by_cases low : evm.gas < externalBaseCost fork access + 3 * wordCount size.toNat +
      (extendMemory evm.memory.size [(start, size)]).cost
  · simp [low]
  · cases lookup : (evm.state.recordAccountRead (toAddressMasked word)).getAccountCode
        (toAddressMasked word) <;>
      simp [low, recordAccountRead, state_accessAddress, lookup, Except.mapError]

/-- With the one-counter meter, EXTCODECOPY short of its price halts the frame.

The price includes the access to the account and memory growth.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_extcodecopy
    -- Take the four operands, the rest of the stack and the kind of access.
    {word start offset size : U256} {rest : List U256} {access : AccessKind}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is EXTCODECOPY.
    (hbyte : code[pc] = 0x3c)
    -- The access is cold if the address is outside the set of accessed addresses.
    (haccess : AccessKind.of (toAddressMasked word) substate.accessedAddresses = access)
    -- The frame cannot pay for the access, the copy and the growth of memory.
    (hgas : gas < externalBaseCost fork access + 3 * wordCount size.toNat +
      (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (word :: start :: offset :: size :: rest) memory gas state
        substate returnData)
      -- The frame halts out of gas with its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem hss hle => by
    subst hcode hpc hmem hss
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode rfl (Fork.frontier_le _))
      instruction_extcodecopy, (extcodecopyStep_eq_outOfGas_iff hst haccess).mpr
        (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, EXTCODECOPY short of its price halts the frame.

The price includes the access to the account and memory growth. -/
theorem price_short_of_extcodecopy
    -- Take the four operands, the rest of the stack and the kind of access.
    {word start offset size : U256} {rest : List U256} {access : AccessKind}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is EXTCODECOPY.
    (hbyte : code[pc] = 0x3c)
    -- The access is cold if the address is outside the set of accessed addresses.
    (haccess : AccessKind.of (toAddressMasked word) substate.accessedAddresses = access)
    -- The frame cannot pay for the access, the copy and the growth of memory.
    (hgas : gas < externalBaseCost fork access + 3 * wordCount size.toNat +
      (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (word :: start :: offset :: size :: rest) memory gas state
        substate returnData)
      -- It halts out of gas with its starting state and substate, even if the code is missing.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_extcodecopy hlt hbyte haccess hgas).toSpec

/-- With the one-counter meter, LOGn short of its price halts the frame.

The frame may be static.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_log {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    -- The list `words` holds `n` words, the topics of the log.
    (hlen : words.length = n.val)
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to LOGn.
    (decoded : Op.decode byte = some (.log n))
    -- The frame holds less gas than the price of the log plus the growth of memory.
    --
    -- The price is `G_log` of 375, plus `G_logtopic` of 375 per topic (Yellow Paper Appendix G).
    --
    -- It adds `G_logdata` of 8 for each byte of the size (Yellow Paper Appendix G).
    --
    -- It adds `C_mem` of the growth (Yellow Paper Appendix H.1).
    (hgas : gas < logCost n.val size + (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [← hlen] at hgas
    -- The step charges before it checks for a static frame, and the charge fails.
    --
    -- In a static frame, the Yellow Paper halts by `Z` whatever the gas.
    --
    -- Yellow Paper section 9.4.2, Exceptional Halting, defines `Z`.
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode decoded (Fork.frontier_le _))
      (instruction_log n), ← hlen, logStep_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, LOGn short of its price halts the frame.

The frame may be static. -/
theorem price_short_of_log {n : Fin 5} {byte : UInt8} {start size : U256} {words rest : List U256}
    -- The list `words` holds `n` words, the topics of the log.
    (hlen : words.length = n.val)
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to LOGn.
    (decoded : Op.decode byte = some (.log n))
    -- The frame holds less gas than the price of the log plus the growth of memory.
    (hgas : gas < logCost n.val size + (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: size :: (words ++ rest)) memory gas state substate
        returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_log hlen hlt hbyte decoded hgas).toSpec

/-- RETURN with less gas than the price of the growth of memory fails out of gas.

The price is `G_zero` of 0 (Yellow Paper Appendix G).

It adds `C_mem` of the growth (Yellow Paper Appendix H.1). -/
theorem returnStep_eq_error_of_gas_lt {evm : Evm fork Nat} {start size : U256} {rest : List U256}
    -- The stack holds the start and the size of the range, on top of `rest`.
    (hst : evm.stack.val = start :: size :: rest)
    -- The frame holds less gas than the price of the growth of memory.
    (hgas : evm.gas < (extendMemory evm.memory.size [(start, size)]).cost) :
    -- The step fails out of gas.
    returnStep evm = .error .outOfGas := by
  rw [returnStep_cons hst]
  simp [GasMeter.charge, hgas, Except.map]

/-- With the one-counter meter, RETURN short of its price halts the frame.

The price is that of the growth of memory.

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_return {start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds RETURN at the program counter.
    (hbyte : code[pc] = 0xf3)
    -- The frame holds less gas than the price of the growth of memory.
    (hgas : gas < (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    rw [step_of_instruction hlt
      (by rw [hbyte]; exact ofByte_of_decode (op := .«return») rfl (Fork.frontier_le _))
      instruction_return, returnStep_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- With the one-counter meter, RETURN short of its price halts the frame.

The price is that of the growth of memory. -/
theorem price_short_of_return {start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds RETURN at the program counter.
    (hbyte : code[pc] = 0xf3)
    -- The frame holds less gas than the price of the growth of memory.
    (hgas : gas < (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_return hlt hbyte hgas).toSpec

/-- From Byzantium, with the one-counter meter, REVERT short of its price halts the frame.

The price is that of the growth of memory.

It halts out of gas, not with the revert error, so it keeps no gas (EIP-140 §Specification).

The step is monotone in gas, since it also fails with less gas. -/
theorem price_shortG_of_revert
    -- The fork is Byzantium or later, where EIP-140 adds REVERT.
    (hfork : .byzantium ≤ fork)
    -- The start and the size of the range, and the stack below them.
    {start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds REVERT at the program counter.
    (hbyte : code[pc] = 0xfd)
    -- The frame holds less gas than the price of the growth of memory.
    --
    -- EIP-140 §Specification gives REVERT the price of RETURN.
    (hgas : gas < (extendMemory memory.size [(start, size)]).cost) :
    -- Over the steps from frames monotone in gas, the frame at `pc` stops, with less gas too.
    SpecG fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  At.faultG_outOfGas_of_fails_le fun evm hcode _ hpc hst hmem _ hle => by
    subst hcode hpc hmem
    -- REVERT is RETURN with the revert error, so its step fails where the step of RETURN fails.
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode (op := .revert) rfl hfork)
      (instruction_revert hfork), revertStep_eq,
      returnStep_eq_error_of_gas_lt hst (Nat.lt_of_le_of_lt hle hgas)]
    rfl

/-- From Byzantium, with the one-counter meter, REVERT short of its price halts the frame.

The price is that of the growth of memory.

It halts out of gas, not with the revert error, so it keeps no gas (EIP-140 §Specification). -/
theorem price_short_of_revert
    -- The fork is Byzantium or later, where EIP-140 adds REVERT.
    (hfork : .byzantium ≤ fork)
    -- The start and the size of the range, and the stack below them.
    {start size : U256} {rest : List U256}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds REVERT at the program counter.
    (hbyte : code[pc] = 0xfd)
    -- The frame holds less gas than the price of the growth of memory.
    (hgas : gas < (extendMemory memory.size [(start, size)]).cost) :
    -- The frame at `pc` stops.
    Spec fork (At code message pc (start :: size :: rest) memory gas state substate returnData)
      -- The frame halted out of gas, with no output, no gas, and its starting state and substate.
      (Faulted .outOfGas state substate) :=
  (price_shortG_of_revert hfork hlt hbyte hgas).toSpec

open Lean.Parser.Tactic

/-- Proves that the opcode runs an instruction of a table whose errors halt only the frame.

For an opcode that exists only from some fork, a hypothesis must bound the fork. -/
syntax "evm_halts_frame" : tactic

macro_rules
  | `(tactic| evm_halts_frame) => `(tactic| first
      | exact .stackOnly rfl
      | exact .controlFlow rfl
      | exact .memoryData rfl
      | exact .returnOp rfl
      | exact .transientStorage rfl
      | exact .logOp rfl
      -- The tables of DUPN, SWAPN, EXCHANGE, REVERT, TLOAD and TSTORE check the fork.
      | exact .stackOnly (ite_eq_left (by evm_fork))
      | exact .returnOp (ite_eq_left (by evm_fork))
      | exact .transientStorage (ite_eq_left (by evm_fork)))

/-- Proves that the gas is below the constant price of the opcode.

The price is a number once the opcode is known; it is compared with the gas or a bound. -/
syntax "evm_gas_below_price" : tactic

macro_rules
  | `(tactic| evm_gas_below_price) => `(tactic| (simp only [Op.constantGas]; first
      | decide
      | exact Nat.lt_of_lt_of_le (by assumption) (by decide)
      | exact Nat.lt_of_le_of_lt (by assumption) (by decide)
      | (evm_prices; evm_omega)))

-- The halt tactic also tries these cases, besides those of the other halt rules.
macro_rules
  | `(tactic| evm_fault [$ls,*]) => `(tactic| first
      | (refine' stack_short ?lt ?op ?dec ?words ?len
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         case words => evm_immediate [$ls,*]
         -- The words of DUPN, SWAPN and EXCHANGE come from the byte, so they are evaluated here.
         case len => ((try simp only [List.length_cons, List.length_nil, UInt8.reduceToNat,
           Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceXor]) <;> evm_omega))
      | (refine' immediate_invalid ?lt ?op ?dec ?words
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         case words => evm_immediate [$ls,*])
      | (refine' stack_overflow ?lt ?op ?dec ?table ?words ?over
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         case table => evm_halts_frame
         case words => evm_immediate [$ls,*]
         case over => ((try simp only [List.length_cons, List.length_nil, STACK_LIMIT,
           UInt8.reduceToNat, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceXor]) <;>
           evm_omega))
      | (refine' gas_short ?lt ?op ?dec ?table ?gas
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         case table => evm_halts_frame
         case gas => evm_gas_below_price)
      | (refine' gas_short_of_environmentStep ?lt ?op ?dec ?table ?gas
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         -- The table of an opcode that a fork adds checks that fork.
         case table => first
           | rfl
           | exact dite_eq_left (by evm_fork)
           | exact ite_eq_left (by evm_fork)
         case gas => evm_gas_below_price)
      | (refine' gas_short_of_accountStep ?lt ?op ?dec ?table ?gas
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case dec => refine ofByte_of_decode rfl ?_; evm_fork
         -- The tables of SELFBALANCE and EXTCODEHASH check the fork.
         case table => first
           | rfl
           | exact ite_eq_left (by evm_fork)
         case gas => evm_gas_below_price)
      | (refine' gas_short_of_sload ?lt ?op ?gas
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case gas => evm_gas_below_price)
      | (refine' stipend_short_of_sstore ?lt ?op ?since ?stipend
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         -- A named fork is compared by evaluation, an unnamed one by a hypothesis.
         case since => first
           | decide
           | evm_fork
         case stipend => first
           | decide
           | (simp only [CALL_STIPEND]; evm_omega))
      | fail "no rule of an exceptional halt applies to the opcode at the program counter")

end EthLib.Execution.Evm.Logic
