module

public import EthLib.Execution.Proofs.Evm.Logic.MeterReach
public import EthLib.Execution.Proofs.Evm.Logic.Cost

/-!
# Proofs: costs under the state gas meter

A cost over checked code under one counter bounds the gas that the state gas meter spends.

It bounds the execution gas and the reservoir together, along a run that sends no message.

Source: the reservoir of [EIP-8037][eip8037].

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

variable {fork : EthLib.Base.Fork}

/-- A cost over checked code holds under the state gas meter, on the execution gas and reservoir. -/
theorem Costs.covered {P Q : Evm fork Nat → Prop} {cost : Nat}
    -- Under one counter, each frame of `P` reaches a frame of `Q`, spending at most `cost`.
    (h : Costs (Step fork) P Q cost)
    -- Each frame of the precondition has checked code, its flags, an opcode position and no error.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    -- The frames of the postcondition stop with no error, or with a revert.
    (ends : ∀ low, Q low → low.running = false ∧ Carried low.error)
    -- The frame `high` follows a frame of `P`, and its execution gas fits a word.
    {high : Evm fork StateGasMeter} (covered : Covered P high) :
    -- The frame `high` reaches a frame `after` under the state gas meter.
    ∃ after, Reaches (Step fork) high after ∧
      -- The frame `after` follows a frame of `Q`, and its execution gas fits a word.
      Covered Q after ∧
      -- The execution gas and the reservoir together drop by at most `cost`.
      high.gas.gasLeft + high.gas.reservoir ≤ after.gas.gasLeft + after.gas.reservoir + cost := by
  obtain ⟨low, hp, ⟨meter, below, rfl⟩, fits⟩ := covered
  obtain ⟨supported, flags, boundary, start⟩ := ready low hp
  obtain ⟨after, reached, hq, paid⟩ := h low hp
  obtain ⟨stopped, carried⟩ := ends after hq
  obtain ⟨high', covers, highReached, ledger⟩ := reached.meterCovers supported flags boundary
    (fun _ => start) carried ⟨fits, .inl ⟨meter, below, rfl⟩⟩
  -- The ledger starts with the excess of the execution gas and the reservoir over the counter.
  have kept := ledger (meter.gasLeft + meter.reservoir - low.gas) (by
    simp only [Ledger, gas_withStateGas]
    omega)
  obtain ⟨m, hm, rfl⟩ := covers.followsMeter_of_stopped stopped
  refine ⟨_, highReached, ⟨after, hq, ⟨m, hm, rfl⟩, covers.1⟩, ?_⟩
  simp only [Ledger, gas_withStateGas] at kept ⊢
  omega

end EthLib.Execution.Evm.Logic
