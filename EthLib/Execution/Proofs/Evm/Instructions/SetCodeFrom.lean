module

public import EthLib.Execution.Evm.Instructions.SetCodeFrom
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData

/-!
# Proofs: `Evm.Instructions.SetCodeFrom`

This file proves that SETCODEFROM halts in a static frame and in the frame of a system contract.

It also proves that SETCODEFROM keeps memory.

[EIP-8298][eip8298] adds the instruction at Hegotá.

[eip8298]: https://github.com/ethereum/EIPs/blob/f4a9f9655ee88ed923ceac6cb6271820477e11c5/EIPS/eip-8298.md#setcodefrom
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- SETCODEFROM in a static frame halts before it pops its word. -/
theorem setcodefromStep_of_isStatic {evm : Evm fork Meter} (h : evm.message.isStatic = true) :
    setcodefromStep fork evm = .error .writeInStaticContext := by
  unfold setcodefromStep
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  rfl

/-- SETCODEFROM in the frame of a system contract halts before it pops its word.

The frame must not be static, where the first halt comes first. -/
theorem setcodefromStep_of_isSystemContract {evm : Evm fork Meter}
    (hs : evm.message.isStatic = false)
    (h : Blocks.isSystemContract fork evm.message.currentTarget = true) :
    setcodefromStep fork evm = .error .codeChangeInSystemContract := by
  unfold setcodefromStep
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs])),
    ite_eq_left_of_eq_true _ _ (eq_true h)]
  rfl

/-- SETCODEFROM keeps memory. -/
theorem memory_setcodefromOpStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setcodefromOpStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory := by
  cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  unfold setcodefromStep at h
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  by_cases hc : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  -- The pop, the access, the charge and the read of the source keep memory.
  have m2 : e2.memory = evm.memory := (memory_chargeGas h2).trans
    ((memory_accessAddress e1 (Base.toAddressMasked w)).trans (popWord_eq_ok h1).2.1)
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨valid, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (memory_pushWord h3).trans m2
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      have m4 : e4.memory = evm.memory := (memory_chargeGas h4).trans m2
      split at h
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        have m8 : e8.memory = e7.memory := by
          cases h8
          rfl
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (memory_pushWord h6).trans (m8.trans ((memory_chargeGas h7).trans m4))
      · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        cases h8
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (memory_pushWord h6).trans m4
  · exact m2

end EthLib.Execution.Evm
