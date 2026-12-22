module

public import EthLib.Execution.Proofs.Evm.OpTables.Stack
public import EthLib.Execution.Proofs.Evm.OpTables.Memory
public import EthLib.Execution.Proofs.Evm.OpTables.State

/-!
# Proofs: each instruction that gives the next frame follows the tables

The instructions are those that send no message: all but the calls and the creations.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- Each instruction that gives the next frame follows the tables. -/
theorem instruction_follows {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter} {takes leaves : Nat} (hrun : instruction fork op = some run)
    (hw : op.stackWords (immediateByte evm.code evm.pc) = some (takes, leaves))
    -- Exclude a frame environment before Hegotá, which gives an immediate revert.
    (plain : op = .selfdestruct → ¬ (fork < .hegota ∧ evm.message.txEnv.frame.isSome = true))
    (h : run evm = .ok after) : FollowsTables takes leaves (op.constantGas fork) evm after := by
  apply instruction_cases hrun <;> intro hf
  · exact (stackOnlyStep_moves hf hw h).toFollows
  · exact (controlFlowStep_moves hf hw h).toFollows
  · exact (memoryDataStep_moves hf hw h).toFollows
  · exact (returnOpStep_moves hf hw h).toFollows
  · exact (environmentStep_moves hf hw h).toFollows
  · exact (accountStep_moves hf hw h).toFollows
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
      simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw <;>
      obtain ⟨rfl, rfl⟩ := hw
    · exact (sloadStep_moves h).toFollows
    · exact sstoreStep_follows h
  · exact (transientStorageStep_moves hf hw h).toFollows
  · exact (logOpStep_moves hf hw h).toFollows
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact selfdestructStep_follows (plain rfl) h
  · exact (frameStep_moves hf hw h).toFollows
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact setselfdelegateStep_follows h

end EthLib.Execution.Evm
