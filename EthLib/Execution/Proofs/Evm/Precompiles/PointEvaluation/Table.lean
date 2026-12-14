module

public import EthLib.Execution.Proofs.Evm.Precompiles.PointEvaluation
public import EthLib.Execution.Evm.Precompiles.Table
import EthLib.Base.Proofs.MapM
import EthLib.Execution.Proofs.Evm.Precompiles.Table

/-!
# Proofs: the point evaluation in the precompile table

From Dencun, the table runs the point evaluation at address `0x0a`, as EIP-4844 adds it.

A call there succeeds or fails exactly as the precompile does.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.PointEvaluation

open EthLib.Base (Fork)

/-- The table has a precompile at `0x0a` exactly from Dencun, the fork that adds it. -/
theorem isPrecompile_iff (fork : Fork) : isPrecompile fork 0x0a = true ↔ .dencun ≤ fork := by
  simp [isPrecompile, addedAt]

/-- The table prices a call to `0x0a` at the price of the point evaluation.

It assumes that the fork has a precompile at that address. -/
theorem price_eq {fork : Fork} (data : ByteArray)
    -- The fork has a precompile at `0x0a`.
    (active : isPrecompile fork 0x0a = true) :
    price fork 0x0a data = some GAS_POINT_EVALUATION := by
  simp [price, active]

/-- The table runs the point evaluation at `0x0a` and wraps its errors.

It assumes that the fork has a precompile at that address. -/
theorem run_eq {fork : Fork} (data : ByteArray) (gas : Nat)
    -- The fork has a precompile at `0x0a`.
    (active : isPrecompile fork 0x0a = true) :
    run fork 0x0a data gas = some ((pointEvaluation data gas).mapError .pointEvaluation) := by
  simp [run, active]

/-- A call to `0x0a` succeeds exactly when the fork is Dencun or later and the precompile does. -/
theorem run_eq_ok_iff (fork : Fork) (data : ByteArray) (gas : Nat) (out : ByteArray) :
    run fork 0x0a data gas = some (.ok out) ↔
      .dencun ≤ fork ∧ pointEvaluation data gas = .ok out := by
  by_cases active : Fork.dencun ≤ fork
  -- From Dencun, the call is that of the precompile, with its errors wrapped.
  · rw [run_eq data gas ((isPrecompile_iff fork).mpr active), Option.some.injEq,
      Base.mapError_ok_iff]
    simp [active]
  -- Before Dencun, the table has no precompile at `0x0a`.
  · rw [run_eq_none_of_lt (address := 0x0a) rfl (Nat.lt_of_not_le active)]
    simp [active]

/-- A call to `0x0a` fails exactly when the fork is Dencun or later and the precompile fails.

The error of the call wraps the error of the precompile. -/
theorem run_eq_error_iff (fork : Fork) (data : ByteArray) (gas : Nat) (e : PrecompileError) :
    run fork 0x0a data gas = some (.error e) ↔
      .dencun ≤ fork ∧
        ∃ err, pointEvaluation data gas = .error err ∧ e = .pointEvaluation err := by
  by_cases active : Fork.dencun ≤ fork
  -- From Dencun, the call is that of the precompile, with its errors wrapped.
  · rw [run_eq data gas ((isPrecompile_iff fork).mpr active), Option.some.injEq,
      Base.mapError_eq_error_iff]
    simp [active, eq_comm]
  -- Before Dencun, the table has no precompile at `0x0a`.
  · rw [run_eq_none_of_lt (address := 0x0a) rfl (Nat.lt_of_not_le active)]
    simp [active]

end EthLib.Execution.Evm.Precompiles.PointEvaluation
