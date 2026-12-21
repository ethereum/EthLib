module

public import EthLib.Execution.Proofs.Evm.Call.Halts
public import EthLib.Execution.Proofs.Evm.Call.MeterRules

/-!
# Proofs: a message that fails ends at the baseline of its meter

A revert and an exceptional halt restore the meter of EIP-8037 to its baseline.

A message keeps that baseline, so it ends a failure with no spill and its reservoir there.

A child frame starts with its baseline at the reservoir it receives.

So a failed child gives its parent back the reservoir it received, and no spill.

Source: [EIP-8037][eip8037], its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- A call that fails ends with no spill, and its reservoir at the baseline it started with. -/
theorem StateGasMeter.processMessage_of_error {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended)
    (failed : ended.val.error ≠ none) :
    ended.val.gas.spill = 0 ∧ ended.val.gas.reservoir = meter.baseline := by
  -- The message keeps the baseline of the meter it starts with.
  have baseline := StateGasMeter.processMessage_baseline h
  -- It ends rolled back or halted, which sets the spill to 0 and the reservoir to the baseline.
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp failed
  obtain ⟨before, gas⟩ : ∃ before, ended.val.gas = GasMeter.rollback before ∨
      ended.val.gas = GasMeter.exhaust before := by
    by_cases reverted : e = .revert
    · obtain ⟨before, gas⟩ := gas_processMessage_of_revert h (reverted ▸ he)
      exact ⟨before, .inl gas⟩
    · obtain ⟨before, gas⟩ := gas_processMessage_of_halt h he reverted
      exact ⟨before, .inr gas⟩
  rcases gas with gas | gas
  all_goals
    rw [gas] at baseline ⊢
    exact ⟨rfl, baseline⟩

/-- A creation that fails ends with no spill, and its reservoir at the baseline it started with. -/
theorem StateGasMeter.processCreateMessage_of_error {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (failed : ended.val.error ≠ none) :
    ended.val.gas.spill = 0 ∧ ended.val.gas.reservoir = meter.baseline := by
  -- The message keeps the baseline of the meter it starts with.
  have baseline := StateGasMeter.processCreateMessage_baseline h
  -- It ends rolled back or halted, which sets the spill to 0 and the reservoir to the baseline.
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp failed
  obtain ⟨before, gas⟩ : ∃ before, ended.val.gas = GasMeter.rollback before ∨
      ended.val.gas = GasMeter.exhaust before := by
    by_cases reverted : e = .revert
    · obtain ⟨before, gas⟩ := gas_processCreateMessage_of_revert h (reverted ▸ he)
      exact ⟨before, .inl gas⟩
    · obtain ⟨before, gas⟩ := gas_processCreateMessage_of_halt h he reverted
      exact ⟨before, .inr gas⟩
  rcases gas with gas | gas
  all_goals
    rw [gas] at baseline ⊢
    exact ⟨rfl, baseline⟩

end EthLib.Execution.Evm
