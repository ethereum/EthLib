module

public import EthLib.Execution.Proofs.Evm.Precompiles.Modexp.Core
public import EthLib.Execution.Evm.Precompiles.Table
import EthLib.Base.Proofs.MapM
import EthLib.Execution.Proofs.Evm.Precompiles.Table

/-!
# Proofs: MODEXP in the precompile table

From Byzantium, the table runs MODEXP at address `0x05`.

EIP-198 adds the precompile, and EIP-609 includes it at Byzantium.

A call there succeeds or fails exactly as the precompile does.

From Fusaka, EIP-7823 fails a length above 1024 bytes whatever the gas.

The table still quotes a price for such a call.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Modexp

open EthLib.Base (Fork)

/-- The table has a precompile at `0x05` exactly from Byzantium, the fork that adds it. -/
theorem isPrecompile_iff (fork : Fork) : isPrecompile fork 0x05 = true ↔ fork ≥ .byzantium := by
  simp [isPrecompile, addedAt]

/-- The table prices a call to `0x05` as MODEXP does.

It assumes that the fork has a precompile at that address. -/
theorem price_eq {fork : Fork} (data : ByteArray)
    -- The fork has a precompile at `0x05`.
    (active : isPrecompile fork 0x05 = true) :
    price fork 0x05 data = some (requiredGas fork data (parseLengths data)) := by
  simp [price, active]

/-- The table runs MODEXP at `0x05` and wraps its errors.

It assumes that the fork has a precompile at that address. -/
theorem run_eq {fork : Fork} (data : ByteArray) (gas : Nat)
    -- The fork has a precompile at `0x05`.
    (active : isPrecompile fork 0x05 = true) :
    run fork 0x05 data gas = some ((modexp fork data gas).mapError .modexp) := by
  simp [run, active]

/-- A call to `0x05` succeeds exactly when the fork is Byzantium or later and MODEXP succeeds. -/
theorem run_eq_ok_iff {fork : Fork} {data : ByteArray} {gas : Nat} {out : ByteArray} :
    -- The call to `0x05` returns the output `out`.
    run fork 0x05 data gas = some (.ok out) ↔
      -- The fork is Byzantium or later.
      fork ≥ .byzantium ∧
      -- The bound on the lengths applies from Fusaka only.
      (fork ≥ .fusaka →
        -- The base length is then at most 1024 bytes.
        (parseLengths data).base ≤ MAX_LENGTH_BYTES ∧
          -- The exponent length is then at most 1024 bytes.
          (parseLengths data).exponent ≤ MAX_LENGTH_BYTES ∧
          -- The modulus length is then at most 1024 bytes.
          (parseLengths data).modulus ≤ MAX_LENGTH_BYTES) ∧
      -- The gas is at least the price.
      requiredGas fork data (parseLengths data) ≤ gas ∧
      -- The output is the result that the precompile computes.
      out = compute data (parseLengths data) := by
  by_cases hf : fork ≥ .byzantium
  -- From Byzantium, the call is that of MODEXP, with its errors wrapped.
  · rw [run_eq data gas ((isPrecompile_iff fork).mpr hf), Option.some.injEq,
      Base.mapError_ok_iff, modexp_eq_ok_iff]
    exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩
  -- Before Byzantium, the table has no precompile at `0x05`.
  · rw [run_eq_none_of_lt (address := 0x05) rfl (Nat.lt_of_not_le hf)]
    simp [hf]

/-- A call to `0x05` that succeeds returns as many bytes as the modulus length. -/
theorem run_ok_size {fork : Fork} {data : ByteArray} {gas : Nat} {out : ByteArray}
    (h : run fork 0x05 data gas = some (.ok out)) : out.size = (parseLengths data).modulus := by
  rw [(run_eq_ok_iff.mp h).2.2.2]
  exact compute_size _ _

/-- A call to `0x05` fails exactly when the fork is Byzantium or later and MODEXP fails. -/
theorem run_eq_error_iff {fork : Fork} {data : ByteArray} {gas : Nat} {e : PrecompileError} :
    -- The call to `0x05` fails with `e`, the error of the first failed check.
    run fork 0x05 data gas = some (.error e) ↔
      -- The fork is Byzantium or later.
      fork ≥ .byzantium ∧
      -- Either, from Fusaka, the base length is more than 1024 bytes, whatever the gas.
      ((fork ≥ .fusaka ∧ MAX_LENGTH_BYTES < (parseLengths data).base ∧
          -- The error reports the base length.
          e = .modexp (.lengthTooLarge .base (parseLengths data).base)) ∨
        -- Or, from Fusaka, the base length passes; EIP-7823 names no order, so it sets only `e`.
        (fork ≥ .fusaka ∧ (parseLengths data).base ≤ MAX_LENGTH_BYTES ∧
          -- The exponent length is more than 1024 bytes.
          MAX_LENGTH_BYTES < (parseLengths data).exponent ∧
          -- The error reports the exponent length.
          e = .modexp (.lengthTooLarge .exponent (parseLengths data).exponent)) ∨
        -- Or, from Fusaka, the base length is at most 1024 bytes.
        (fork ≥ .fusaka ∧ (parseLengths data).base ≤ MAX_LENGTH_BYTES ∧
          -- The exponent length is at most 1024 bytes.
          (parseLengths data).exponent ≤ MAX_LENGTH_BYTES ∧
          -- The modulus length is more than 1024 bytes.
          MAX_LENGTH_BYTES < (parseLengths data).modulus ∧
          -- The error reports the modulus length.
          e = .modexp (.lengthTooLarge .modulus (parseLengths data).modulus)) ∨
        -- Or the lengths pass the bound, which applies from Fusaka only.
        ((fork ≥ .fusaka →
          -- The base length is then at most 1024 bytes.
          (parseLengths data).base ≤ MAX_LENGTH_BYTES ∧
            -- The exponent length is then at most 1024 bytes.
            (parseLengths data).exponent ≤ MAX_LENGTH_BYTES ∧
            -- The modulus length is then at most 1024 bytes.
            (parseLengths data).modulus ≤ MAX_LENGTH_BYTES) ∧
          -- The gas is less than the price.
          gas < requiredGas fork data (parseLengths data) ∧
          -- The error carries the price and the gas.
          e = .modexp (.outOfGas (requiredGas fork data (parseLengths data)) gas))) := by
  by_cases hf : fork ≥ .byzantium
  -- From Byzantium, each error of MODEXP gives one error of the table, and back.
  · rw [run_eq data gas ((isPrecompile_iff fork).mpr hf), Option.some.injEq,
      Base.mapError_eq_error_iff]
    constructor
    · rintro ⟨err, herr, rfl⟩
      rcases modexp_eq_error_iff.mp herr with
        ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact ⟨hf, .inl ⟨h1, h2, rfl⟩⟩
      · exact ⟨hf, .inr (.inl ⟨h1, h2, h3, rfl⟩)⟩
      · exact ⟨hf, .inr (.inr (.inl ⟨h1, h2, h3, h4, rfl⟩))⟩
      · exact ⟨hf, .inr (.inr (.inr ⟨h1, h2, rfl⟩))⟩
    · rintro ⟨-, cases⟩
      rcases cases with
        ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact ⟨_, modexp_eq_error_iff.mpr (.inl ⟨h1, h2, rfl⟩), rfl⟩
      · exact ⟨_, modexp_eq_error_iff.mpr (.inr (.inl ⟨h1, h2, h3, rfl⟩)), rfl⟩
      · exact ⟨_, modexp_eq_error_iff.mpr (.inr (.inr (.inl ⟨h1, h2, h3, h4, rfl⟩))), rfl⟩
      · exact ⟨_, modexp_eq_error_iff.mpr (.inr (.inr (.inr ⟨h1, h2, rfl⟩))), rfl⟩
  -- Before Byzantium, the table has no precompile at `0x05`.
  · rw [run_eq_none_of_lt (address := 0x05) rfl (Nat.lt_of_not_le hf)]
    simp [hf]

/-! ## Data the call ignores -/

/-- Zero bytes appended to the call data leave the price of the table unchanged. -/
theorem price_append_zeros (fork : Fork) (data : ByteArray) (n : Nat) :
    price fork 0x05 (data ++ ByteArray.mk (Array.replicate n 0)) = price fork 0x05 data := by
  by_cases active : isPrecompile fork 0x05 = true
  · simp only [price_eq _ active, parseLengths_append_zeros, requiredGas_append_zeros]
  · simp [price, active]

/-- Zero bytes appended to the call data leave a call to `0x05` unchanged. -/
theorem run_append_zeros (fork : Fork) (data : ByteArray) (n gas : Nat) :
    run fork 0x05 (data ++ ByteArray.mk (Array.replicate n 0)) gas = run fork 0x05 data gas := by
  by_cases active : isPrecompile fork 0x05 = true
  · simp only [run_eq _ _ active, modexp_append_zeros]
  · simp [run, active]

/-- Bytes appended past the last byte that the lengths describe leave a call to `0x05` unchanged. -/
theorem run_append_excess (fork : Fork) (data extra : ByteArray) (gas : Nat)
    -- The call data holds every byte that the three lengths describe.
    (h : BASE_OFFSET + (parseLengths data).base + (parseLengths data).exponent +
      (parseLengths data).modulus ≤ data.size) :
    run fork 0x05 (data ++ extra) gas = run fork 0x05 data gas := by
  by_cases active : isPrecompile fork 0x05 = true
  · simp only [run_eq _ _ active, modexp_append_excess fork data extra gas h]
  · simp [run, active]

end EthLib.Execution.Evm.Precompiles.Modexp
