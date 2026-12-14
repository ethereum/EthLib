module

public import EthLib.Execution.Proofs.Evm.Precompiles.Modexp.Encoding
public import EthLib.Execution.Proofs.Evm.Precompiles.Modexp.Gas
public import EthLib.Execution.Proofs.Evm.Precompiles.Modexp.Core
public import EthLib.Execution.Proofs.Evm.Precompiles.Modexp.Errors
public import EthLib.Execution.Evm.Precompiles.Table

set_option autoImplicit false

public section

namespace EthLib.Execution.Evm.Precompiles.Modexp

open EthLib.Base (Fork)

/-- Byzantium adds MODEXP at address `0x05`. -/
theorem addedAt_modexp : addedAt 0x05 = some Fork.byzantium := rfl

/-- MODEXP is active at address `0x05` from Byzantium. -/
theorem isPrecompile_modexp_iff (fork : Fork) :
    isPrecompile fork 0x05 = true ↔ Fork.byzantium ≤ fork := by
  change decide (Fork.byzantium ≤ fork) = true ↔ Fork.byzantium ≤ fork
  simp only [decide_eq_true_eq]

/-- From Byzantium, the table quotes the required gas for every MODEXP input. -/
theorem price_modexp (fork : Fork) (data : ByteArray) :
    price fork 0x05 data =
      if Fork.byzantium ≤ fork then some (requiredGas fork data (parseLengths data))
      else none := by
  cases fork <;> rfl

/-- From Byzantium, the table runs MODEXP and wraps its errors. -/
theorem run_modexp (fork : Fork) (data : ByteArray) (gas : Nat) :
    run fork 0x05 data gas =
      if Fork.byzantium ≤ fork then some ((modexp fork data gas).mapError .modexp) else none := by
  cases fork <;> rfl

/-- The table returns `none` for MODEXP exactly before Byzantium. -/
theorem run_modexp_eq_none_iff (fork : Fork) (data : ByteArray) (gas : Nat) :
    run fork 0x05 data gas = none ↔ ¬ Fork.byzantium ≤ fork := by
  by_cases h : Fork.byzantium ≤ fork <;> simp [run_modexp, h]

/-- MODEXP succeeds at an active address when the lengths pass and the gas covers the price. -/
theorem run_modexp_eq_ok_iff {fork : Fork} {data : ByteArray} {gas : Nat} {out : ByteArray} :
    run fork 0x05 data gas = some (.ok out) ↔
      Fork.byzantium ≤ fork ∧
      (Fork.fusaka ≤ fork →
        (parseLengths data).base ≤ MAX_LENGTH_BYTES ∧
          (parseLengths data).exponent ≤ MAX_LENGTH_BYTES ∧
          (parseLengths data).modulus ≤ MAX_LENGTH_BYTES) ∧
      requiredGas fork data (parseLengths data) ≤ gas ∧
      out = compute data (parseLengths data) := by
  rw [← modexp_eq_ok_iff]
  by_cases h : Fork.byzantium ≤ fork
  · cases hrun : modexp fork data gas <;> simp [run_modexp, h, hrun, Except.mapError]
  · simp [run_modexp, h]

/-- A successful MODEXP dispatch returns as many bytes as the declared modulus length. -/
theorem run_modexp_ok_size {fork : Fork} {data : ByteArray} {gas : Nat} {out : ByteArray}
    (h : run fork 0x05 data gas = some (.ok out)) : out.size = (parseLengths data).modulus := by
  rw [(run_modexp_eq_ok_iff.mp h).2.2.2]
  exact compute_size _ _

/-- A MODEXP dispatch error wraps the first length error or the out-of-gas error. -/
theorem run_modexp_eq_error_iff {fork : Fork} {data : ByteArray} {gas : Nat}
    {err : PrecompileError} :
    run fork 0x05 data gas = some (.error err) ↔
      Fork.byzantium ≤ fork ∧ ∃ e, modexp fork data gas = .error e ∧ err = .modexp e := by
  by_cases h : Fork.byzantium ≤ fork
  · cases hrun : modexp fork data gas with
    | ok out => simp [run_modexp, h, hrun, Except.mapError]
    | error e =>
      simp only [run_modexp, h, ite_true, true_and, hrun, Except.mapError,
        Option.some.injEq, Except.error.injEq]
      exact ⟨fun he => ⟨e, rfl, he.symm⟩, fun ⟨_, rfl, he⟩ => he.symm⟩
  · simp [run_modexp, h]

/-- From Fusaka, the price is the complexity times the iterations, with a minimum of 500 gas. -/
theorem gasCost_of_fusaka_le {fork : Fork} (h : Fork.fusaka ≤ fork) (b m e head : Nat) :
    gasCost fork b m e head = max 500 (complexity fork b m * iterations fork e head) := by
  simp [gasCost, h, MIN_GAS]

/-- From Fusaka, a length above the cap prevents MODEXP from charging its quoted price. -/
theorem chargedGas_eq_error_of_lengthTooLarge {fork : Fork} {data : ByteArray}
    (hfork : Fork.fusaka ≤ fork)
    (hover : MAX_LENGTH_BYTES < (parseLengths data).base ∨
      MAX_LENGTH_BYTES < (parseLengths data).exponent ∨
      MAX_LENGTH_BYTES < (parseLengths data).modulus) :
    ∃ e, chargedGas fork data = .error e := by
  unfold chargedGas checkLengthsAt
  simp only [hfork, ite_true]
  unfold checkLengths
  by_cases hb : MAX_LENGTH_BYTES < (parseLengths data).base
  · simp [hb]
  by_cases he : MAX_LENGTH_BYTES < (parseLengths data).exponent
  · simp [hb, he]
  have hm : MAX_LENGTH_BYTES < (parseLengths data).modulus := by
    simpa [hb, he] using hover
  simp [hb, he, hm]

/-- A failed charge at an active MODEXP address gives the same error at every gas limit. -/
theorem run_modexp_eq_error_of_chargedGas_eq_error {fork : Fork} {data : ByteArray}
    {e : ModexpError} (hfork : Fork.byzantium ≤ fork) (h : chargedGas fork data = .error e)
    (gas : Nat) : run fork 0x05 data gas = some (.error (.modexp e)) := by
  apply run_modexp_eq_error_iff.mpr
  refine ⟨hfork, e, ?_, rfl⟩
  cases hc : checkLengthsAt fork (parseLengths data) with
  | ok u =>
    cases u
    simp [chargedGas, hc] at h
  | error err =>
    have he : err = e := by simpa [chargedGas, hc] using h
    simp [modexp, hc, he]

/-- From Fusaka, the table quotes a price even when a length above the cap makes every call fail. -/
theorem price_run_modexp_of_lengthTooLarge {fork : Fork} {data : ByteArray}
    (hfork : Fork.fusaka ≤ fork)
    (hover : MAX_LENGTH_BYTES < (parseLengths data).base ∨
      MAX_LENGTH_BYTES < (parseLengths data).exponent ∨
      MAX_LENGTH_BYTES < (parseLengths data).modulus) :
    price fork 0x05 data = some (requiredGas fork data (parseLengths data)) ∧
      ∃ e, chargedGas fork data = .error e ∧
        ∀ gas, run fork 0x05 data gas = some (.error (.modexp e)) := by
  have hbyz : Fork.byzantium ≤ fork :=
    Nat.le_trans (by decide : Fork.byzantium ≤ Fork.fusaka) hfork
  obtain ⟨e, he⟩ := chargedGas_eq_error_of_lengthTooLarge hfork hover
  exact ⟨(by simp [price_modexp, hbyz]), e, he,
    run_modexp_eq_error_of_chargedGas_eq_error hbyz he⟩

/-- From Fusaka, the price for input with lengths within the cap is at most 528449536 gas. -/
theorem requiredGas_le {fork : Fork} {data : ByteArray} (hfork : Fork.fusaka ≤ fork)
    (hb : (parseLengths data).base ≤ MAX_LENGTH_BYTES)
    (he : (parseLengths data).exponent ≤ MAX_LENGTH_BYTES)
    (hm : (parseLengths data).modulus ≤ MAX_LENGTH_BYTES) :
    requiredGas fork data (parseLengths data) ≤ 528449536 :=
  gasCost_le hfork hb hm he (exponentHead_lt data _)

/-- From Fusaka, lengths of 1024 bytes and an exponent head of `2 ^ 255` attain the bound. -/
theorem gasCost_eq_bound_of_fusaka_le {fork : Fork} (hfork : Fork.fusaka ≤ fork) :
    gasCost fork 1024 1024 1024 (2 ^ 255) = 528449536 := by
  rw [gasCost_of_fusaka_le hfork, iterations_long hfork (expLen := 1024) (2 ^ 255) (by decide),
    Nat.log2_two_pow]
  simp [complexity, hfork, WORD_BYTES, SMALL_LENGTH_BYTES,
    ITERATIONS_PER_EXTRA_EXPONENT_BYTE, EXPONENT_HEAD_BYTES]

/-- The empty input costs 0 gas from Byzantium, 200 from Berlin, and 500 from Fusaka. -/
theorem price_modexp_empty (fork : Fork) :
    price fork 0x05 ByteArray.empty =
      if Fork.fusaka ≤ fork then some 500
      else if Fork.berlin ≤ fork then some 200
      else if Fork.byzantium ≤ fork then some 0
      else none := by
  have hl : parseLengths ByteArray.empty = ⟨0, 0, 0⟩ := rfl
  have hh : exponentHead ByteArray.empty (⟨0, 0, 0⟩ : Lengths) = 0 := by
    exact readNat_zero_size _ _
  rw [price_modexp, requiredGas, hl, hh]
  change (if Fork.byzantium ≤ fork then some (gasCost fork 0 0 0 0) else none) = _
  cases fork <;> rfl

/-- Appending zero bytes leaves the MODEXP quote unchanged. -/
theorem price_modexp_append_zeros (fork : Fork) (data : ByteArray) (n : Nat) :
    price fork 0x05 (data ++ ByteArray.mk (Array.replicate n 0)) = price fork 0x05 data := by
  simp only [price_modexp, parseLengths_append_zeros, requiredGas_append_zeros]

/-- Appending zero bytes leaves the result of dispatching MODEXP unchanged. -/
theorem run_modexp_append_zeros (fork : Fork) (data : ByteArray) (n gas : Nat) :
    run fork 0x05 (data ++ ByteArray.mk (Array.replicate n 0)) gas = run fork 0x05 data gas := by
  simp only [run_modexp, modexp_append_zeros]

/-- MODEXP dispatch ignores bytes appended after the complete input. -/
theorem run_modexp_append_excess (fork : Fork) (data extra : ByteArray) (gas : Nat)
    (h : BASE_OFFSET + (parseLengths data).base + (parseLengths data).exponent +
      (parseLengths data).modulus ≤ data.size) :
    run fork 0x05 (data ++ extra) gas = run fork 0x05 data gas := by
  simp only [run_modexp, modexp_append_excess fork data extra gas h]

end EthLib.Execution.Evm.Precompiles.Modexp
