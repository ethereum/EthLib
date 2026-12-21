module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Evm.Interpreter
import EthLib.Execution.Proofs.Evm.Instructions.Errors

/-!
# Proofs: `Evm.Interpreter`

This file proves what a step does at each byte of the code.

It also proves how the loop runs steps until the frame stops.

It lifts a property of the errors of each instruction to a step.

No opcode lacks an instruction, so a step never fails at its dispatch for want of one.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ErrorsMeet Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A step past the end of the code stops the frame, as STOP does, and moves past the end. -/
theorem step_of_size_le {evm : Evm fork Meter} (h : evm.code.size ≤ evm.pc) :
    step fork evm = .ok (.next (advance { evm with running := false })) := by
  simp [step, stepWith, Nat.not_lt.mpr h, stopStep, Functor.map, Except.map]

/-- A step on a byte that is no opcode at the fork fails with that byte. -/
theorem step_of_ofByte_eq_none {evm : Evm fork Meter} (h : evm.pc < evm.code.size)
    (none : Op.ofByte fork evm.code[evm.pc] = none) :
    step fork evm = .error (.invalidOpcode evm.code[evm.pc]) := by
  simp [step, stepWith, h, none, throw, throwThe, MonadExceptOf.throw]

/-- A step on a call or a creation runs it.

A step on an opcode with no instruction yet fails with an error that aborts the run.

A pure context must admit the opcode. -/
theorem step_of_instruction_eq_none {evm : Evm fork Meter} {op : Op}
    (h : evm.pc < evm.code.size) (decoded : Op.ofByte fork evm.code[evm.pc] = some op)
    (noInstruction : instruction (Meter := Meter) fork op = none)
    (noMessage : messageInstruction (Meter := Meter) fork op = none)
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true) :
    step fork evm = .error (.unspecifiedOpcode evm.code[evm.pc]) := by
  have pure : (evm.message.txEnv.pure && !op.pureAdmitted) = false := by
    cases hpure : evm.message.txEnv.pure <;> simp_all
  simp [step, stepWith, h, decoded, noInstruction, noMessage, pure, throw, throwThe,
    MonadExceptOf.throw]

/-- A step on an opcode with an instruction runs that instruction.

A pure context must admit the opcode. -/
theorem step_of_instruction {evm : Evm fork Meter} {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} (h : evm.pc < evm.code.size)
    (decoded : Op.ofByte fork evm.code[evm.pc] = some op) (hrun : instruction fork op = some run)
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true) :
    step fork evm = .next <$> run evm := by
  have pure : (evm.message.txEnv.pure && !op.pureAdmitted) = false := by
    cases hpure : evm.message.txEnv.pure <;> simp_all
  simp [step, stepWith, h, decoded, hrun, pure]

/-- A step on a call or a creation runs it, and it may give a message to run first.

A pure context must admit the opcode. -/
theorem step_of_messageInstruction {evm : Evm fork Meter} {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} (h : evm.pc < evm.code.size)
    (decoded : Op.ofByte fork evm.code[evm.pc] = some op)
    (noInstruction : instruction (Meter := Meter) fork op = none)
    (hrun : messageInstruction fork op = some run)
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true) :
    step fork evm = run evm := by
  have pure : (evm.message.txEnv.pure && !op.pureAdmitted) = false := by
    cases hpure : evm.message.txEnv.pure <;> simp_all
  simp [step, stepWith, h, decoded, noInstruction, hrun, pure]

/-- Every opcode has an instruction at each fork from the fork that adds it.

The instruction gives the next frame, or it may send a message, as a call or a creation does. -/
theorem instruction_or_messageInstruction_isSome {op : Op} (h : op.since ≤ fork) :
    (instruction (Meter := Meter) fork op).isSome ∨
      (messageInstruction (Meter := Meter) fork op).isSome := by
  cases op <;> simp only [Op.since] at h <;>
    simp [instruction, messageInstruction, stackOnlyStep, controlFlowStep, memoryDataStep,
      returnOpStep, environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
      selfdestructOpStep, frameStep, setselfdelegateOpStep, callInstruction, callInstructionFor,
      createInstruction, *, HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;>
    by_cases hp : Fork.paris ≤ fork <;> simp [hp]

/-- A byte decodes at a fork only to an opcode that the fork has. -/
theorem since_le_of_ofByte_eq_some {b : UInt8} {op : Op} (h : Op.ofByte fork b = some op) :
    op.since ≤ fork := by
  simp only [Op.ofByte, Option.filter_eq_some_iff] at h
  simpa using h.2

/-- A step on an opcode of the fork runs an instruction of that opcode.

So the step never fails with an unspecified opcode.

A pure context must admit the opcode. -/
theorem step_of_ofByte_eq_some {evm : Evm fork Meter} {op : Op} (h : evm.pc < evm.code.size)
    (decoded : Op.ofByte fork evm.code[evm.pc] = some op)
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true) :
    (∃ run, instruction fork op = some run ∧ step fork evm = .next <$> run evm) ∨
      ∃ run, instruction (Meter := Meter) fork op = none ∧ messageInstruction fork op = some run ∧
        step fork evm = run evm := by
  rcases instruction_or_messageInstruction_isSome (Meter := Meter)
    (since_le_of_ofByte_eq_some decoded) with hi | hm
  · obtain ⟨run, hrun⟩ := Option.isSome_iff_exists.mp hi
    exact .inl ⟨run, hrun, step_of_instruction h decoded hrun admitted⟩
  · cases hi : instruction (Meter := Meter) fork op with
    | some run => exact .inl ⟨run, rfl, step_of_instruction h decoded hi admitted⟩
    | none =>
      obtain ⟨run, hrun⟩ := Option.isSome_iff_exists.mp hm
      exact .inr ⟨run, rfl, hrun, step_of_messageInstruction h decoded hi hrun admitted⟩

/-- A step succeeds exactly when it stops past the end of the code, or runs the opcode it reads.

A pure context must admit that opcode.

If that opcode has an instruction, the instruction gives the next frame.

With no instruction, its call or creation gives the result. -/
theorem step_eq_ok_iff {evm : Evm fork Meter} {result : StepResult fork Meter} :
    -- The step of the frame succeeds with `result` exactly when
    step fork evm = .ok result ↔
      -- past the end of the code, the frame stops as STOP does and moves past the end,
      (evm.code.size ≤ evm.pc ∧ result = .next (advance { evm with running := false })) ∨
        -- or, inside the code, the byte at the counter decodes to the opcode `op`,
        ∃ (_ : evm.pc < evm.code.size) (op : Op), Op.ofByte fork evm.code[evm.pc] = some op ∧
          -- a pure context of EIP-8141 admits that opcode,
          (evm.message.txEnv.pure = true → op.pureAdmitted = true) ∧
          -- and its instruction gives the next frame `after`,
          ((∃ run after, instruction fork op = some run ∧ run evm = .ok after ∧
              result = .next after) ∨
            -- or it has no instruction, and its call or creation gives `result`.
            ∃ run, instruction (Meter := Meter) fork op = none ∧
              messageInstruction fork op = some run ∧ run evm = .ok result) := by
  constructor
  · intro h
    by_cases within : evm.pc < evm.code.size
    · cases decoded : Op.ofByte fork evm.code[evm.pc] with
      | none =>
        rw [step_of_ofByte_eq_none within decoded] at h
        cases h
      | some op =>
        -- A pure context that does not admit the opcode fails the step.
        have admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true := by
          intro hpure
          cases hadm : op.pureAdmitted
          · simp [step, stepWith, within, decoded, hpure, hadm, throw, throwThe,
              MonadExceptOf.throw] at h
          · rfl
        refine .inr ⟨within, op, decoded, admitted, ?_⟩
        rcases step_of_ofByte_eq_some within decoded admitted with
          ⟨run, hrun, he⟩ | ⟨run, hnone, hrun, he⟩
        · rw [he] at h
          obtain ⟨after, hr, rfl⟩ := Base.map_ok_iff.mp h
          exact .inl ⟨run, after, hrun, hr, rfl⟩
        · rw [he] at h
          exact .inr ⟨run, hnone, hrun, h⟩
    · rw [step_of_size_le (Nat.not_lt.mp within)] at h
      cases h
      exact .inl ⟨Nat.not_lt.mp within, rfl⟩
  · rintro (⟨hle, rfl⟩ |
      ⟨within, op, decoded, admitted, ⟨run, after, hrun, hr, rfl⟩ | ⟨run, hnone, hrun, hr⟩⟩)
    · exact step_of_size_le hle
    · rw [step_of_instruction within decoded hrun admitted, hr]
      rfl
    · rw [step_of_messageInstruction within decoded hnone hrun admitted, hr]

/-- A step that succeeds on an opcode runs in a context that admits it. -/
theorem pureAdmitted_of_step_eq_ok {evm : Evm fork Meter} {op : Op}
    {result : StepResult fork Meter} (hlt : evm.pc < evm.code.size)
    (hop : Op.ofByte fork evm.code[evm.pc] = some op) (h : step fork evm = .ok result) :
    evm.message.txEnv.pure = true → op.pureAdmitted = true := by
  rcases step_eq_ok_iff.mp h with ⟨hle, -⟩ | ⟨_, _, hop', admitted, -⟩
  · omega
  · cases Option.some.inj (hop.symm.trans hop')
    exact admitted

/-! ## A property of the errors of a step -/

/-- An instruction that gives the next frame meets a property of its errors.

It needs the property of each error that halts only the frame.

Only four groups of instructions need their own proof. -/
theorem errorsMeet_instruction [LawfulGasMeter Meter] {P : EvmError → Prop}
    -- Each error that halts only the frame meets the property.
    (noAbort : ∀ e : EvmError, e.aborts = false → P e)
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The instruction of the opcode is `run`.
    {op : Op} (hrun : instruction fork op = some run) {evm : Evm fork Meter}
    -- Each instruction of the environment meets the property at `evm`.
    (environment : ∀ {groupRun}, environmentStep fork op = some groupRun →
      ErrorsMeet P (groupRun evm))
    -- So does each instruction that reads another account.
    (account : ∀ {groupRun}, accountStep fork op = some groupRun →
      ErrorsMeet P (groupRun evm))
    -- So does each instruction of storage.
    (storage : ∀ {groupRun}, storageStep op = some groupRun →
      ErrorsMeet P (groupRun evm))
    -- So does SELFDESTRUCT.
    (selfdestruct : ∀ {groupRun}, selfdestructOpStep fork op = some groupRun →
      ErrorsMeet P (groupRun evm))
    -- So does each instruction of a frame transaction, from Hegotá.
    (frame : ∀ {groupRun}, frameStep fork op = some groupRun → ErrorsMeet P (groupRun evm))
    -- So does SETSELFDELEGATE, from Hegotá.
    (selfDelegate : ∀ {groupRun}, setselfdelegateOpStep fork op = some groupRun →
      ErrorsMeet P (groupRun evm)) :
    -- Then the instruction meets it at `evm`.
    ErrorsMeet P (run evm) := by
  -- The errors of each other group of instructions halt only the frame.
  apply instruction_cases hrun <;> intro hf
  · exact (errorsMeet_stackOnlyStep hf evm).imp noAbort
  · exact (errorsMeet_controlFlowStep hf evm).imp noAbort
  · exact (errorsMeet_memoryDataStep hf evm).imp noAbort
  · exact (errorsMeet_returnOpStep hf evm).imp noAbort
  · exact environment hf
  · exact account hf
  · exact storage hf
  · exact (errorsMeet_transientStorageStep hf evm).imp noAbort
  · exact (errorsMeet_logOpStep hf evm).imp noAbort
  · exact selfdestruct hf
  · exact frame hf
  · exact selfDelegate hf

/-- A step meets a property of its errors when the instruction of every opcode meets it.

The property must also hold of the error of a byte that is no opcode.

No hypothesis covers an unspecified opcode: every opcode of a fork has an instruction there. -/
theorem errorsMeet_step {P : EvmError → Prop}
    -- The error of a byte that is no opcode meets the property.
    (invalid : ∀ byte, P (.invalidOpcode byte))
    -- So does the error of an opcode that a proof frame does not admit, from Hegotá.
    (impure : ∀ byte, P (.impureInstruction byte)) {evm : Evm fork Meter}
    -- Each instruction that gives the next frame meets it at `evm`.
    (next : ∀ {op run}, instruction fork op = some run → ErrorsMeet P (run evm))
    -- So does each instruction that may send a message.
    (message : ∀ {op run}, messageInstruction fork op = some run → ErrorsMeet P (run evm)) :
    -- Then the step meets it.
    ErrorsMeet P (step fork evm) := by
  by_cases inCode : evm.pc < evm.code.size
  · cases decoded : Op.ofByte fork evm.code[evm.pc] with
    | none =>
      rw [step_of_ofByte_eq_none inCode decoded]
      exact ErrorsMeet.error (invalid _)
    | some op =>
      by_cases admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true
      · rcases step_of_ofByte_eq_some inCode decoded admitted with
          ⟨run, hrun, h⟩ | ⟨run, -, hrun, h⟩
        · rw [h]
          exact ErrorsMeet.map _ (next hrun)
        · rw [h]
          exact message hrun
      · -- A proof frame halts on an opcode that it does not admit.
        have notAdmitted : (evm.message.txEnv.pure && !op.pureAdmitted) = true := by
          cases hp : evm.message.txEnv.pure <;> cases ha : op.pureAdmitted <;> simp_all
        unfold step stepWith
        simp only [inCode, dite_true, decoded, notAdmitted, ite_true]
        exact ErrorsMeet.error (impure _)
  · rw [step_of_size_le (Nat.le_of_not_lt inCode)]
    exact ErrorsMeet.ok _

/-- A step that gives charges ran the message instruction of the opcode at the program counter.
-/
private theorem stepWithCharges_of_charge {evm : Evm fork Meter} {c : StepCharge}
    (h : (stepWithCharges fork evm).2 = some c) :
    ∃ (inCode : evm.pc < evm.code.size) (op : Op) (run : Evm fork Meter → StepOutcome fork Meter),
      Op.ofByte fork evm.code[evm.pc] = some op ∧ stepWithCharges.message fork op = some run ∧
        stepWithCharges fork evm = run evm := by
  unfold stepWithCharges stepWith at h ⊢
  by_cases inCode : evm.pc < evm.code.size
  · refine ⟨inCode, ?_⟩
    simp only [inCode, dite_true] at h ⊢
    cases decoded : Op.ofByte fork evm.code[evm.pc] with
    | none => simp [decoded, throw, throwThe, MonadExceptOf.throw] at h
    | some op =>
      cases impure : (evm.message.txEnv.pure && !op.pureAdmitted) with
      | true => simp [decoded, impure, throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        cases hi : instruction (Meter := Meter) fork op with
        | some run => simp [decoded, impure, hi] at h
        | none =>
          cases hm : stepWithCharges.message (Meter := Meter) fork op with
          | none => simp [decoded, impure, hi, hm, throw, throwThe, MonadExceptOf.throw] at h
          | some run =>
            exact ⟨op, run, rfl, hm, by simp only [impure, hi, hm, Bool.false_eq_true, ite_false]⟩
  · simp [inCode] at h

/-- A step that gives call charges ran a CALL-family opcode, and its call step gave them. -/
theorem stepWithCharges_charge {evm : Evm fork Meter} {charge : CallCharge}
    -- The step gives the charges `charge` of a call.
    (h : (stepWithCharges fork evm).2 = some (.call charge)) :
    -- The counter is inside the code, and the step has an opcode, a kind of call and a result.
    ∃ (inCode : evm.pc < evm.code.size) (op : Op) (kind : CallKind)
      (result : StepResult fork Meter),
      -- The byte at the counter is that opcode at the fork.
      Op.ofByte fork evm.code[evm.pc] = some op ∧
        -- The opcode runs the call step of that kind, with charges.
        callInstructionWithCharges (Meter := Meter) fork op = some (callStepWithCharges kind) ∧
        -- That call step succeeds with the result and gives `charge`.
        callStepWithCharges kind evm = .ok (result, some charge) ∧
        -- The step gives that result.
        (stepWithCharges fork evm).1 = .ok result := by
  obtain ⟨inCode, op, run, decoded, hm, he⟩ := stepWithCharges_of_charge h
  rw [he] at h ⊢
  refine ⟨inCode, op, ?_⟩
  unfold stepWithCharges.message at hm
  cases hc : callInstructionWithCharges (Meter := Meter) fork op with
  | none =>
    cases hcr : createInstructionWithCharges (Meter := Meter) fork op with
    | none => simp [hc, hcr, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hm
    | some crun =>
      simp only [hc, hcr, Option.map_none, Option.map_some, HOrElse.hOrElse, OrElse.orElse,
        Option.orElse, Option.some.injEq] at hm
      subst hm
      cases hr : crun evm with
      | error e => simp [hr] at h
      | ok p =>
        obtain ⟨result, collided⟩ := p
        cases collided <;> simp [hr] at h
  | some crun =>
    obtain ⟨kind, rfl⟩ : ∃ kind, crun = callStepWithCharges kind := by
      cases op <;> simp [callInstructionWithCharges, callInstructionFor] at hc <;>
        first | exact ⟨_, hc.symm⟩ | exact ⟨_, hc.2.symm⟩
    simp only [hc, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse,
      Option.some.injEq] at hm
    subst hm
    cases hr : callStepWithCharges kind evm with
    | error e => simp [hr] at h
    | ok p =>
      obtain ⟨result, c⟩ := p
      simp only [hr, Option.map_eq_some_iff, StepCharge.call.injEq, exists_eq_right] at h
      subst h
      exact ⟨kind, result, decoded, rfl, hr, by simp [hr]⟩

/-- A step that gives a collision ran CREATE or CREATE2, whose creation step gave that collision.
-/
theorem stepWithCharges_collision {evm : Evm fork Meter} {address : Base.Address} {burned : Nat}
    -- The step gives a collision at `address` that burns `burned` gas.
    (h : (stepWithCharges fork evm).2 = some (.collision address burned)) :
    -- The counter is inside the code, and the step has an opcode, a creation kind and a result.
    ∃ (inCode : evm.pc < evm.code.size) (op : Op) (kind : CreateKind)
      (result : StepResult fork Meter),
      -- The byte at the counter is that opcode at the fork.
      Op.ofByte fork evm.code[evm.pc] = some op ∧
        -- The opcode runs the creation step of that kind, with charges.
        createInstructionWithCharges (Meter := Meter) fork op =
          some (createStepWithCharges kind) ∧
        -- That creation step succeeds with the result and gives the collision.
        createStepWithCharges kind evm = .ok (result, some (address, burned)) ∧
        -- The step gives that result.
        (stepWithCharges fork evm).1 = .ok result := by
  obtain ⟨inCode, op, run, decoded, hm, he⟩ := stepWithCharges_of_charge h
  rw [he] at h ⊢
  refine ⟨inCode, op, ?_⟩
  unfold stepWithCharges.message at hm
  cases hc : callInstructionWithCharges (Meter := Meter) fork op with
  | some crun =>
    simp only [hc, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse,
      Option.some.injEq] at hm
    subst hm
    cases hr : crun evm with
    | error e => simp [hr] at h
    | ok p =>
      obtain ⟨result, charge⟩ := p
      cases charge <;> simp [hr] at h
  | none =>
    cases hcr : createInstructionWithCharges (Meter := Meter) fork op with
    | none => simp [hc, hcr, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hm
    | some crun =>
      obtain ⟨kind, rfl⟩ : ∃ kind, crun = createStepWithCharges kind := by
        cases op <;> simp [createInstructionWithCharges] at hcr <;>
          first | exact ⟨_, hcr.symm⟩ | exact ⟨_, hcr.2.symm⟩
      simp only [hc, hcr, Option.map_none, Option.map_some, HOrElse.hOrElse, OrElse.orElse,
        Option.orElse, Option.some.injEq] at hm
      subst hm
      cases hr : createStepWithCharges kind evm with
      | error e => simp [hr] at h
      | ok p =>
        obtain ⟨result, collided⟩ := p
        cases collided with
        | none => simp [hr] at h
        | some collided =>
          obtain ⟨address', burned'⟩ := collided
          simp only [hr, Option.map_some, Option.some.injEq, StepCharge.collision.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨kind, result, decoded, rfl, hr, by simp [hr]⟩

section Loop

variable {step : Evm fork Meter → Except EvmError (StepResult fork Meter)}
  {decreases : ∀ {evm result}, evm.running = true → step evm = .ok result →
    result.Decreases evm}
  {bound : Nat}
  {runChild : MessageRunner fork Meter bound}
  [LawfulGasMeter Meter]

/-- Over the error monad, an observed frame run gives the same result under two gas bounds.

It needs the same observer, step and frame, and runners of messages that agree below both bounds. -/
theorem runFrameWith_bound_congr
    -- The observer of both runs.
    {observe : RunObserver (Except EvmError) fork Meter}
    -- A second gas bound, with its own runner of messages.
    {bound' : Nat} {runChild' : MessageRunner fork Meter bound'}
    -- The two runners give the same result on each message below both bounds.
    (sameChild : ∀ caller message (lt : message.gas < bound) (lt' : message.gas < bound'),
      runChild' caller message lt' = runChild caller message lt)
    -- The frame that both runs start from.
    {evm : Evm fork Meter}
    -- The frame holds at most `bound` gas.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The frame holds at most `bound'` gas.
    (within' : GasMeter.gasHeld evm.gas ≤ bound') :
    -- Both runs return the same final frame or error.
    Subtype.val <$> runFrameWith observe step decreases bound' runChild' evm within' =
      Subtype.val <$> runFrameWith observe step decreases bound runChild evm within := by
  induction h : measure evm using Nat.strongRecOn generalizing evm within within' with
  | _ n ih =>
    subst h
    by_cases running : evm.running = true
    · cases hs : step evm with
      | error e =>
        rw [runFrameWith, runFrameWith, dite_eq_left running, dite_eq_left running]
        split <;> rename_i hs1 <;> (rw [hs] at hs1; cases hs1)
        cases observe (.step evm (.error e)) with
        | error e' => rfl
        | ok _ =>
          by_cases ab : e.aborts = true <;>
            simp [ab, bind, Except.bind, Functor.map, Except.map, pure,
              Except.pure, throw, throwThe, MonadExceptOf.throw]
      | ok result =>
        cases result with
        | next after =>
          rw [runFrameWith, runFrameWith, dite_eq_left running, dite_eq_left running]
          split <;> rename_i hs1 <;> (rw [hs] at hs1; cases hs1)
          cases observe (.step evm (.ok (.next after))) with
          | error e => rfl
          | ok _ => exact ih _ (decreases running hs) _ _ rfl
        | child caller message resume =>
          rw [runFrameWith, runFrameWith, dite_eq_left running, dite_eq_left running]
          split <;> rename_i hs1 <;> (rw [hs] at hs1; cases hs1)
          -- The second runner gives what the first gives on the message of the step.
          have lt := Nat.lt_of_lt_of_le (decreases running hs).1 within
          simp only [show ∀ lt', runChild' caller message lt' = runChild caller message lt from
            fun lt' => sameChild caller message lt lt']
          cases observe (.step evm (.ok (.child caller message resume))) with
          | error e => rfl
          | ok _ =>
            dsimp only [bind, Except.bind]
            cases runChild caller message lt with
            | error e => rfl
            | ok child =>
              obtain ⟨child, used⟩ := child
              dsimp only
              cases observe (.ended child) with
              | error e => rfl
              | ok _ =>
                dsimp only
                have hcases : (∃ e, resume child = .error e) ∨
                    ∃ after, resume child = .ok after := by
                  cases h : resume child with
                  | error e => exact Or.inl ⟨e, rfl⟩
                  | ok after => exact Or.inr ⟨after, rfl⟩
                rcases hcases with ⟨e, hres⟩ | ⟨after, hres⟩
                · split <;> rename_i hres1 <;> (rw [hres] at hres1; cases hres1)
                  by_cases ab : e.aborts = true <;>
                    simp [ab, Functor.map, Except.map, pure, Except.pure,
                      throw, throwThe, MonadExceptOf.throw]
                · split <;> rename_i hres1 <;> (rw [hres] at hres1; cases hres1)
                  exact ih _ ((decreases running hs).2 child _ used hres) _ _ rfl
    · rw [runFrameWith, runFrameWith, dite_eq_right running, dite_eq_right running]
      rfl

/-- The loop with no observer unfolds to one step of the loop in the monad of errors. -/
theorem runFrame_unfold
    -- Let `evm` be a frame.
    (evm : Evm fork Meter)
    -- The frame holds at most `bound` gas.
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run from the frame is one step of the loop, then the rest of the run.
    runFrame step decreases bound runChild evm within =
      -- A running frame takes a step.
      if running : evm.running then
        match result : step evm with
        -- A step that fails aborts the run if its error aborts, and halts the frame otherwise.
        | .error e => if e.aborts then .error e else .ok (exceptionalHalt evm e)
        -- A step that gives the next frame lets the loop go on from it.
        | .ok (.next after) =>
          have lower : measure after < measure evm := decreases running result
          runFrame step decreases bound runChild after
            (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)
        -- A step that sends a message has the runner run it.
        | .ok (.child caller message resume) =>
          have lower := decreases running result
          match runChild caller message (Nat.lt_of_lt_of_le lower.1 within) with
          -- A runner that fails makes the run fail with its error.
          | .error e => .error e
          -- A runner that gives the frame `child` lets the step resume on it.
          | .ok ⟨child, used⟩ =>
            match resumed : resume child with
            -- A resume that fails aborts the run or halts the frame, as a failed step does.
            | .error e => if e.aborts then .error e else .ok (exceptionalHalt evm e)
            -- A resume that gives a frame lets the loop go on from it.
            | .ok after =>
              have lower : measure after < measure evm := lower.2 child after used resumed
              runFrame step decreases bound runChild after
                (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)
      -- A stopped frame stays as it is.
      else .ok evm := by
  unfold runFrame
  rw [runFrameWith]
  by_cases running : evm.running
  · simp only [running, dite_true]
    symm
    split <;> rename_i hs <;> symm <;> split <;> rename_i h <;> rw [hs] at h <;> cases h
    · simp only [bind, Except.bind, pure, Except.pure]
      rename_i e
      by_cases aborts : e.aborts <;>
        simp [aborts, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]
    · simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · generalize runChild _ _ _ = c
      rcases c with e | ⟨child, used⟩
      · rfl
      dsimp only [bind, Except.bind, pure, Except.pure]
      split <;> rename_i hr <;> symm <;> split <;> rename_i h <;> rw [hr] at h <;> cases h
      · rename_i e
        by_cases aborts : e.aborts <;>
          simp [aborts, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]
      · simp only [Functor.map, Except.map]
  · simp [running, Functor.map, Except.map, pure, Except.pure]

/-- The loop leaves a stopped frame as it is. -/
theorem runFrame_of_running_eq_false {evm : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound} (stopped : evm.running = false) :
    runFrame step decreases bound runChild evm within = .ok evm := by
  rw [runFrame_unfold]
  simp [stopped]

/-- A step that fails with an error that aborts makes the whole run fail with that error. -/
theorem runFrame_of_step_eq_abort {evm : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound} {e : EvmError}
    (running : evm.running = true) (failed : step evm = .error e) (aborts : e.aborts = true) :
    runFrame step decreases bound runChild evm within = .error e := by
  rw [runFrame_unfold]
  simp only [running, dite_true]
  split <;> simp_all

/-- A step that fails with any other error halts the frame exceptionally.

The frame is left with no gas and no output. -/
theorem runFrame_of_step_eq_error {evm : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound} {e : EvmError} (running : evm.running = true)
    (failed : step evm = .error e) (halts : e.aborts = false) :
    runFrame step decreases bound runChild evm within = .ok (exceptionalHalt evm e) := by
  rw [runFrame_unfold]
  simp only [running, dite_true]
  split <;> simp_all

/-- A step that gives the next frame lets the loop go on from it. -/
theorem runFrame_of_step_eq_next {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound} (running : evm.running = true)
    (next : step evm = .ok (.next after)) :
    runFrame step decreases bound runChild evm within =
      runFrame step decreases bound runChild after
        (Nat.le_trans (gasHeld_le_of_measure_lt
          (show measure after < measure evm from decreases running next)) within) := by
  rw [runFrame_unfold]
  simp only [running, dite_true]
  split <;> rename_i heq <;> rw [next] at heq <;> cases heq
  rfl

/-- A step that sends a message, whose resume gives a frame, lets the loop go on from that frame. -/
theorem runFrame_of_step_eq_child {evm caller after : Evm fork Meter} {message : Message fork}
    -- Let `resume` go on from the frame that the message gives.
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Let `child` be a frame that holds at most the gas of the message.
    {child : { child : Evm fork Meter // GasMeter.gasHeld child.gas ≤ message.gas }}
    -- The frame holds at most `bound` gas.
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The frame is running.
    (running : evm.running = true)
    -- The step sends a message, with the frame `caller` and a resume.
    (sent : step evm = .ok (.child caller message resume))
    -- The message has less gas than `bound`.
    (lt : message.gas < bound)
    -- The runner runs the message to the frame `child`.
    (ran : runChild caller message lt = .ok child)
    -- The resume on `child` gives the frame `after`.
    (resumed : resume child.1 = .ok after) :
    -- The run from the frame is the run from `after`.
    runFrame step decreases bound runChild evm within =
      runFrame step decreases bound runChild after
        (Nat.le_trans (gasHeld_le_of_measure_lt
          ((decreases running sent).2 child.1 after child.2 resumed)) within) := by
  rw [runFrame_unfold]
  simp only [running, dite_true]
  split <;> rename_i heq <;> rw [sent] at heq <;> cases heq
  split <;> rename_i hchild
  · rw [ran] at hchild
    cases hchild
  · rw [ran] at hchild
    cases hchild
    split <;> rename_i hresume <;> rw [resumed] at hresume <;> cases hresume
    rfl

/-- A step that sends a message, whose resume fails with an error that does not abort, halts. -/
theorem runFrame_of_step_eq_child_error {evm caller : Evm fork Meter} {message : Message fork}
    -- Let `resume` go on from the frame that the message gives.
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Let `child` be a frame that holds at most the gas of the message.
    {child : { child : Evm fork Meter // GasMeter.gasHeld child.gas ≤ message.gas }}
    -- The frame holds at most `bound` gas.
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- Let `e` be an error.
    {e : EvmError}
    -- The frame is running.
    (running : evm.running = true)
    -- The step sends a message, with the frame `caller` and a resume.
    (sent : step evm = .ok (.child caller message resume))
    -- The message has less gas than `bound`.
    (lt : message.gas < bound)
    -- The runner runs the message to the frame `child`.
    (ran : runChild caller message lt = .ok child)
    -- The resume on `child` fails with `e`.
    (failed : resume child.1 = .error e)
    -- The error does not abort the run.
    (halts : e.aborts = false) :
    -- The run gives the frame halted exceptionally with that error.
    runFrame step decreases bound runChild evm within = .ok (exceptionalHalt evm e) := by
  rw [runFrame_unfold]
  simp only [running, dite_true]
  split <;> rename_i heq <;> rw [sent] at heq <;> cases heq
  split <;> rename_i hchild
  · rw [ran] at hchild
    cases hchild
  · rw [ran] at hchild
    cases hchild
    split <;> rename_i hresume <;> rw [failed] at hresume <;> cases hresume
    simp [halts]

/-- A step that sends a message, whose resume fails with an aborting error, makes the run fail. -/
theorem runFrame_of_step_eq_child_abort {evm caller : Evm fork Meter} {message : Message fork}
    -- Let `resume` go on from the frame that the message gives.
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Let `child` be a frame that holds at most the gas of the message.
    {child : { child : Evm fork Meter // GasMeter.gasHeld child.gas ≤ message.gas }}
    -- The frame holds at most `bound` gas.
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- Let `e` be an error.
    {e : EvmError}
    -- The frame is running.
    (running : evm.running = true)
    -- The step sends a message, with the frame `caller` and a resume.
    (sent : step evm = .ok (.child caller message resume))
    -- The message has less gas than `bound`.
    (lt : message.gas < bound)
    -- The runner runs the message to the frame `child`.
    (ran : runChild caller message lt = .ok child)
    -- The resume on `child` fails with `e`.
    (failed : resume child.1 = .error e)
    -- The error aborts the run.
    (aborts : e.aborts = true) :
    -- The run fails with that error.
    runFrame step decreases bound runChild evm within = .error e := by
  rw [runFrame_unfold]
  simp only [running, dite_true]
  split <;> rename_i heq <;> rw [sent] at heq <;> cases heq
  split <;> rename_i hchild
  · rw [ran] at hchild
    cases hchild
  · rw [ran] at hchild
    cases hchild
    split <;> rename_i hresume <;> rw [failed] at hresume <;> cases hresume
    simp [aborts]

/-- A step that sends a message, which the runner fails to run, makes the run fail.

The run fails with the error of the runner. -/
theorem runFrame_of_runChild_eq_error {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {within : GasMeter.gasHeld evm.gas ≤ bound} {e : EvmError} (running : evm.running = true)
    (sent : step evm = .ok (.child caller message resume)) (lt : message.gas < bound)
    (failed : runChild caller message lt = .error e) :
    runFrame step decreases bound runChild evm within = .error e := by
  rw [runFrame_unfold]
  simp only [running, dite_true]
  split <;> rename_i heq <;> rw [sent] at heq <;> cases heq
  split <;> rename_i hchild <;> rw [failed] at hchild <;> cases hchild
  rfl

/-- Induction on the loop with no observer: its cases in order, each given the value of the run. -/
theorem runFrame_induct
    -- Let `motive` be a property of a frame, its bound on held gas and the result of its run.
    (motive : (evm : Evm fork Meter) → GasMeter.gasHeld evm.gas ≤ bound →
      Except EvmError (Evm fork Meter) → Prop)
    -- A step aborts.
    (case1 : ∀ evm within, evm.running = true → ∀ e, step evm = .error e → e.aborts = true →
      motive evm within (.error e))
    -- A step halts.
    (case2 : ∀ evm within, evm.running = true → ∀ e, step evm = .error e → ¬e.aborts = true →
      motive evm within (.ok (exceptionalHalt evm e)))
    -- A step goes on.
    (case3 : ∀ evm within, evm.running = true → ∀ after, step evm = .ok (.next after) →
      ∀ (lower : measure after < measure evm),
        motive after (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)
          (runFrame step decreases bound runChild after
            (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)) →
        motive evm within
          (runFrame step decreases bound runChild after
            (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)))
    -- A step sends a message, which fails.
    (case4 : ∀ evm within, evm.running = true → ∀ caller message resume,
      step evm = .ok (.child caller message resume) →
      ∀ (lower : StepResult.Decreases evm (.child caller message resume)) e,
        runChild caller message (Nat.lt_of_lt_of_le lower.1 within) = .error e →
        motive evm within (.error e))
    -- Or the resume of the message aborts.
    (case5 : ∀ evm within, evm.running = true → ∀ caller message resume,
      step evm = .ok (.child caller message resume) →
      ∀ (lower : StepResult.Decreases evm (.child caller message resume)) child
        (used : GasMeter.gasHeld child.gas ≤ message.gas),
        runChild caller message (Nat.lt_of_lt_of_le lower.1 within) = .ok ⟨child, used⟩ →
        ∀ e, resume child = .error e → e.aborts = true → motive evm within (.error e))
    -- Or the resume halts.
    (case6 : ∀ evm within, evm.running = true → ∀ caller message resume,
      step evm = .ok (.child caller message resume) →
      ∀ (lower : StepResult.Decreases evm (.child caller message resume)) child
        (used : GasMeter.gasHeld child.gas ≤ message.gas),
        runChild caller message (Nat.lt_of_lt_of_le lower.1 within) = .ok ⟨child, used⟩ →
        ∀ e, resume child = .error e → ¬e.aborts = true →
          motive evm within (.ok (exceptionalHalt evm e)))
    -- Or the resume goes on.
    (case7 : ∀ evm within, evm.running = true → ∀ caller message resume,
      step evm = .ok (.child caller message resume) →
      ∀ (lower : StepResult.Decreases evm (.child caller message resume)) child
        (used : GasMeter.gasHeld child.gas ≤ message.gas),
        runChild caller message (Nat.lt_of_lt_of_le lower.1 within) = .ok ⟨child, used⟩ →
        ∀ after, resume child = .ok after →
        ∀ (lower : measure after < measure evm),
          motive after (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)
            (runFrame step decreases bound runChild after
              (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)) →
          motive evm within
            (runFrame step decreases bound runChild after
              (Nat.le_trans (gasHeld_le_of_measure_lt lower) within)))
    -- Or the frame is stopped.
    (case8 : ∀ evm within, ¬evm.running = true → motive evm within (.ok evm))
    -- Let `evm` be a frame.
    (evm : Evm fork Meter)
    -- The frame holds at most `bound` gas.
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The property holds of the frame and its run.
    motive evm within (runFrame step decreases bound runChild evm within) := by
  induction h : measure evm using Nat.strongRecOn generalizing evm with
  | _ n ih =>
  rw [runFrame_unfold]
  split
  · rename_i running
    split
    · rename_i e hs
      split
      · exact case1 evm within running e hs ‹_›
      · exact case2 evm within running e hs ‹_›
    · rename_i after hs
      have lower : measure after < measure evm := decreases running hs
      exact case3 evm within running after hs lower (ih _ (h ▸ lower) _ _ rfl)
    · rename_i caller message resume hs
      have d := decreases running hs
      dsimp only
      split
      · rename_i e hc
        exact case4 evm within running caller message resume hs d e hc
      · rename_i child used hc
        split
        · rename_i e hr
          split
          · exact case5 evm within running caller message resume hs d child used hc e hr ‹_›
          · exact case6 evm within running caller message resume hs d child used hc e hr ‹_›
        · rename_i after hr
          have lower : measure after < measure evm := d.2 child after used hr
          exact case7 evm within running caller message resume hs d child used hc after hr lower
            (ih _ (h ▸ lower) _ _ rfl)
  · exact case8 evm within ‹_›

/-- A run ends with no more gas than the frame it starts from.

The recursion of messages needs this bound, so that a message gives back at most its own gas. -/
theorem gasHeld_runFrame_le {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame step decreases bound runChild evm within = .ok after) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
  revert h
  refine runFrame_induct
    (motive := fun evm _ r => r = .ok after → GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within <;> intros <;> rename_i h
  all_goals first
    | (cases h; done)
    | (cases h; simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]; omega)
    | (cases h; exact Nat.le_refl _)
    | (rename_i lower ih; exact Nat.le_trans (ih h) (gasHeld_le_of_measure_lt lower))

/-- A run fails only with an error that aborts, when its runner of messages fails only so. -/
theorem aborts_of_runFrame_eq_error
    (aborts : ∀ caller message lt e, runChild caller message lt = .error e → e.aborts = true)
    {evm : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound} {e : EvmError}
    (h : runFrame step decreases bound runChild evm within = .error e) : e.aborts = true := by
  revert h
  refine runFrame_induct (motive := fun _ _ r => r = .error e → e.aborts = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within <;> intros <;> rename_i h
  all_goals first
    | (cases h; done)
    | (rename_i ih; exact ih h)
    | (cases h; assumption)
    | (cases h; exact aborts _ _ _ _ (by assumption))

/-- Every run that succeeds ends with a stopped frame. -/
theorem running_runFrame {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame step decreases bound runChild evm within = .ok after) :
    after.running = false := by
  revert h
  refine runFrame_induct (motive := fun _ _ r => r = .ok after → after.running = false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within <;> intros <;> rename_i h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (cases h; assumption)
    | (rename_i ih; exact ih h)
    | (cases h; simp_all)

/-- A run keeps the size of memory a multiple of 32 when each of its steps keeps it. -/
theorem size_runFrame_mod
    -- A step that gives the next frame keeps the size of memory a multiple of 32.
    (next : ∀ {evm after : Evm fork Meter}, evm.memory.size % 32 = 0 →
      step evm = .ok (.next after) → after.memory.size % 32 = 0)
    -- A step that gives a message gives a resume whose frame keeps it a multiple of 32 too.
    (resumes : ∀ {evm caller child after : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}, evm.memory.size % 32 = 0 →
      step evm = .ok (.child caller message resume) → resume child = .ok after →
      after.memory.size % 32 = 0)
    -- Let `evm` and `after` be frames.
    {evm after : Evm fork Meter}
    -- The frame holds at most `bound` gas.
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The size of memory of the frame is a multiple of 32.
    (hmod : evm.memory.size % 32 = 0)
    -- The run from the frame gives `after`.
    (h : runFrame step decreases bound runChild evm within = .ok after) :
    -- The size of memory of `after` is a multiple of 32.
    after.memory.size % 32 = 0 := by
  revert hmod h
  refine runFrame_induct (motive := fun evm _ r => evm.memory.size % 32 = 0 → r = .ok after →
    after.memory.size % 32 = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within <;> intros <;> rename_i hmod h
  all_goals first
    | (cases h; done)
    | (cases h; exact hmod)
    | (rename_i result _ ih; exact ih (next hmod result) h)
    | (rename_i resumed _ ih; exact ih (resumes hmod (by assumption) resumed) h)

end Loop

/-- An exceptional halt drops the output and records the error. -/
theorem exceptionalHalt_output (evm : Evm fork Meter) (e : EvmError) :
    (exceptionalHalt evm e).output = .empty ∧ (exceptionalHalt evm e).error = some e :=
  ⟨rfl, rfl⟩

end EthLib.Execution.Evm
