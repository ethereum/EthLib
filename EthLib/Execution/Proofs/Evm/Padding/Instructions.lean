module

public import EthLib.Execution.Proofs.Evm.Padding.Stack
public import EthLib.Execution.Proofs.Evm.Padding.Frame
public import EthLib.Execution.Proofs.Evm.Padding.State
public import EthLib.Execution.Proofs.Evm.Padding.Messages

/-!
# Proofs: each instruction but CODESIZE runs the same on code of the same bytes

An instruction that gives the next frame keeps the code, so its frame has the other code.

A call or a creation does so for the caller and for each frame that resumes from it.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- SETSELFDELEGATE runs the same on code with the same bytes.

It reads the stack, the gas, the message and the code of the state, never the code of the frame. -/
theorem setselfdelegateStep_swapsCode :
    SwapsCode (setselfdelegateStep (Meter := Meter) fork) := by
  intro evm code jumps _ _
  unfold setselfdelegateStep
  swap_code_simp
  by_cases hs : evm.message.isStatic = true
  · simp only [hs, ite_true]
    rfl
  simp only [hs, Bool.false_eq_true, ite_false]
  rcases hp : evm.stack.pop with e | ⟨w, st⟩
  · simp only [Padding.error_bind_eq, Padding.map_error_eq]
  simp only [EthLib.Base.ok_bind]
  rcases hg : GasMeter.charge evm.gas GasCosts.SETSELFDELEGATE_ACCESS_GAS with e | g
  · simp only [Padding.error_bind_eq, Padding.map_error_eq]
  simp only [EthLib.Base.ok_bind]
  -- Only the state is read, so the two reads of the account code are the same.
  have hac : accountCode { evm with stack := st, gas := g, code, validJumpDestinations := jumps }
      evm.message.currentTarget =
      accountCode { evm with stack := st, gas := g } evm.message.currentTarget := rfl
  rw [hac]
  rcases hc : accountCode { evm with stack := st, gas := g } evm.message.currentTarget with e | c
  · simp only [Padding.error_bind_eq, Padding.map_error_eq]
  simp only [EthLib.Base.ok_bind]
  by_cases hd : (!(evm.message.creating && c.isEmpty) && !isDelegation fork c) = true
  · simp only [hd, ite_true]
    rfl
  simp only [hd, Bool.false_eq_true, ite_false]
  by_cases hz : Base.toAddressMasked w = NULL_ADDRESS
  · simp only [hz, ite_true]
    rfl
  simp only [hz, ite_false]
  -- The write reads only the state and the message, so both frames pay the same.
  rcases hw : GasMeter.charge g (if evm.message.creating then 0 else
      selfDelegateWriteGas evm.state evm.message.currentTarget c
        (ecdsaDisabledIndicator (Base.toAddressMasked w))) with e | g'
  · simp only [Padding.error_bind_eq, Padding.map_error_eq]
  · simp only [EthLib.Base.ok_bind, EthLib.Base.map_ok]

/-- Each instruction that gives the next frame runs the same on the same bytes.

CODESIZE is the exception, since it reads the size of the code. -/
theorem instruction_swapsCode {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) (hsize : op ≠ .codesize) :
    SwapsCode run := by
  unfold instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact stackOnlyStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact controlFlowStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact memoryDataStep_swapsCode hf hsize
  rcases orElse_eq_some hrun with hf | hrun
  · exact returnOpStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact environmentStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact accountStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact storageStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact transientStorageStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact logOpStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hrun
  · exact selfdestructOpStep_swapsCode hf
  rcases orElse_eq_some hrun with hf | hf
  · exact frameStep_swapsCode hf
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact setselfdelegateStep_swapsCode

omit [GasMeter Meter] in
/-- A run that swaps the code, run on its own code, keeps the code of each frame it gives. -/
theorem SwapsCode.code_eq {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : SwapsCode run) {evm after : Evm fork Meter} (hr : run evm = .ok after) :
    after.code = evm.code ∧ after.validJumpDestinations = evm.validJumpDestinations := by
  have := h evm evm.code evm.validJumpDestinations (fun _ => rfl) (fun _ => rfl)
  rw [hr] at this
  have := congrArg (fun r => (Except.map Evm.code r, Except.map Evm.validJumpDestinations r)) this
  simp only [Functor.map, Except.map, Prod.mk.injEq, Except.ok.injEq] at this
  exact this

omit [GasMeter Meter] in
/-- A run that swaps the code, run on its own code, gives each frame with that code again. -/
theorem SwapsCodeChild.withCode_self
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} (h : SwapsCodeChild run)
    {evm : Evm fork Meter} {result : StepResult fork Meter} (hr : run evm = .ok result) :
    StepResult.withCode evm.code evm.validJumpDestinations result = result := by
  have := h evm evm.code evm.validJumpDestinations (fun _ => rfl) (fun _ => rfl)
  rw [hr] at this
  exact (Except.ok.inj this).symm

end EthLib.Execution.Evm
