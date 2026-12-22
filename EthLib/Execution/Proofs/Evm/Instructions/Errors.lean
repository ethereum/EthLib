module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Evm.Instructions.ControlFlow
public import EthLib.Execution.Evm.Instructions.LogData
public import EthLib.Execution.Evm.Instructions.MemoryData
public import EthLib.Execution.Evm.Instructions.Return
public import EthLib.Execution.Evm.Instructions.StackOnly
public import EthLib.Execution.Evm.Instructions.Storage
public import EthLib.Execution.Evm.Instructions.TransientStorage
import EthLib.Execution.Proofs.Evm.Machine.Stack

/-!
# Proofs: instructions whose errors halt only the current frame

These are the stack, control flow, memory, return, log and transient storage instructions.

The file also covers a charge followed by a push, the body of an instruction that reads a value.

SLOAD reads storage, and its errors halt only the frame too.

With a lawful meter, none of them aborts the whole execution.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ErrorsMeet Fork U256)

variable {fork : Fork} {Meter : Type}

/-- A pop cannot abort the execution. -/
theorem errorsMeet_popWord (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (popWord evm) := by
  refine ErrorsMeet.bind (fun e h => ?_) fun _ _ => ErrorsMeet.pure _
  rw [(Stack.pop_eq_error_iff.mp h).2]
  rfl

/-- A push cannot abort the execution. -/
theorem errorsMeet_pushWord (evm : Evm fork Meter) (x : U256) :
    ErrorsMeet (·.aborts = false) (pushWord evm x) := by
  refine ErrorsMeet.bind (fun e h => ?_) fun _ _ => ErrorsMeet.pure _
  rw [(Stack.push_eq_error_iff.mp h).2]
  rfl

/-- The pops of the topics of a log cannot abort the execution. -/
theorem errorsMeet_popTopics (n : Nat) :
    ∀ evm : Evm fork Meter, ErrorsMeet (·.aborts = false) (popTopics evm n) := by
  induction n with
  | zero => exact fun _ => ErrorsMeet.pure _
  | succ n ih =>
    exact fun _ => ErrorsMeet.bind (errorsMeet_popWord _) fun _ _ =>
      ErrorsMeet.bind (ih _) fun _ _ => ErrorsMeet.pure _

variable [GasMeter Meter]

/-- A check of gas cannot abort the execution. -/
theorem errorsMeet_checkGas (evm : Evm fork Meter) (amount : Nat) :
    ErrorsMeet (·.aborts = false) (checkGas evm amount) := by
  unfold checkGas
  split
  · exact ErrorsMeet.throw rfl
  · exact ErrorsMeet.pure _

variable [LawfulGasMeter Meter]

/-- With a lawful meter, a charge of gas cannot abort the execution. -/
theorem errorsMeet_chargeGas (evm : Evm fork Meter) (amount : Nat) :
    ErrorsMeet (·.aborts = false) (chargeGas evm amount) := by
  refine ErrorsMeet.bind (fun e h => ?_) fun _ _ => ErrorsMeet.pure _
  -- A lawful meter fails a charge only for lack of gas.
  rw [LawfulGasMeter.charge_error h]
  rfl

/-- With a lawful meter, a charge of state gas cannot abort the execution. -/
theorem errorsMeet_chargeStateGas (evm : Evm fork Meter) (amount : Nat) :
    ErrorsMeet (·.aborts = false) (chargeStateGas evm amount) := by
  refine ErrorsMeet.bind (fun e h => ?_) fun _ _ => ErrorsMeet.pure _
  rw [LawfulGasMeter.chargeState_error h]
  rfl

/-- With a lawful meter, a charge of gas and of the growth of memory cannot abort the execution. -/
theorem errorsMeet_chargeGasAndMemory (evm : Evm fork Meter) (cost : Nat)
    (ranges : List (U256 × U256)) :
    ErrorsMeet (·.aborts = false) (chargeGasAndMemory evm cost ranges) :=
  ErrorsMeet.bind (errorsMeet_chargeGas _ _) fun _ _ => ErrorsMeet.pure _

/-- With a lawful meter, an instruction that charges, then pushes a word, cannot abort the run. -/
theorem errorsMeet_readFrame (cost : Nat) (value : Evm fork Meter → U256) (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (readFrame cost value evm) :=
  ErrorsMeet.bind (errorsMeet_chargeGas _ _) fun _ _ =>
    ErrorsMeet.bind (errorsMeet_pushWord _ _) fun _ _ => ErrorsMeet.pure _

/-- Check that each part of an instruction can halt only its own frame. -/
local macro "no_abort" : tactic =>
  `(tactic| repeat' (first
    | exact ErrorsMeet.ok _
    | exact ErrorsMeet.pure _
    | exact errorsMeet_popWord _
    | exact errorsMeet_pushWord _ _
    | exact errorsMeet_chargeGas _ _
    | exact errorsMeet_chargeGasAndMemory _ _ _
    | exact errorsMeet_popTopics _ _
    | exact ErrorsMeet.throw rfl
    | exact ErrorsMeet.error rfl
    | refine ErrorsMeet.bind ?_ fun _ _ => ?_
    | split))

variable {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}

/-- With a lawful meter, an instruction that touches only the stack, or KECCAK256, cannot abort. -/
theorem errorsMeet_stackOnlyStep
    (hstep : stackOnlyStep fork op = some run) (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (run evm) := by
  cases op <;> simp only [stackOnlyStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [unaryOp, binaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN,
        swapN, dupnStep, swapnStep, exchangeStep]
       no_abort)

/-- With a lawful meter, a control flow instruction cannot abort the execution. -/
theorem errorsMeet_controlFlowStep
    (hstep : controlFlowStep op = some run) (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (run evm) := by
  cases op <;> simp only [controlFlowStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;> simp only [stopStep, jumpStep, jumpiStep, readFrame, jumpdestStep] <;> no_abort

/-- With a lawful meter, an instruction that moves bytes through memory or a buffer cannot abort. -/
theorem errorsMeet_memoryDataStep
    (hstep : memoryDataStep op = some run) (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (run evm) := by
  cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;>
    simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, calldataloadStep, copyToMemory,
      returndatacopyStep, readFrame] <;> no_abort

/-- With a lawful meter, RETURN or REVERT cannot abort the execution. -/
theorem errorsMeet_returnOpStep
    (hstep : returnOpStep fork op = some run) (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (run evm) := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [returnStep, revertStep, haltWithOutput]; no_abort)

/-- With a lawful meter, a log instruction cannot abort the execution. -/
theorem errorsMeet_logOpStep
    (hstep : logOpStep op = some run) (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (run evm) := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  simp only [logStep]
  no_abort

/-- With a lawful meter, a transient storage instruction cannot abort the execution. -/
theorem errorsMeet_transientStorageStep
    (hstep : transientStorageStep fork op = some run) (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (run evm) := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hstep <;> split at hstep <;>
    simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep <;>
    simp only [tloadStep, tstoreStep] <;> no_abort

/-- With a lawful meter, SLOAD cannot abort the execution. -/
theorem errorsMeet_sloadStep (evm : Evm fork Meter) :
    ErrorsMeet (·.aborts = false) (sloadStep evm) := by
  -- The access to the slot and the record of its read cannot fail.
  simp only [sloadStep]
  no_abort

end EthLib.Execution.Evm
