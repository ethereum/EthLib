module

public import EthLib.Execution.Proofs.Evm.Precompiles.Blake2f
public import EthLib.Execution.Evm.Precompiles.Table
import EthLib.Base.Proofs.MapM
import EthLib.Execution.Proofs.Evm.Precompiles.Table

/-!
# Proofs: BLAKE2F in the precompile table

From Istanbul, the table runs BLAKE2F at address `0x09`.

EIP-152 adds the precompile, and EIP-1679 includes it at Istanbul.

A call there succeeds or fails exactly as the precompile does.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Blake2f

open EthLib.Base (Fork)

/-- The table has a precompile at `0x09` exactly from Istanbul, the fork that adds it. -/
theorem isPrecompile_iff (fork : Fork) : isPrecompile fork 0x09 = true ↔ .istanbul ≤ fork := by
  simp [isPrecompile, addedAt]

/-- The table prices a call to `0x09` as BLAKE2F does.

It assumes that the fork has a precompile at that address. -/
theorem price_eq {fork : Fork} (data : ByteArray)
    -- The fork has a precompile at `0x09`.
    (active : isPrecompile fork 0x09 = true) :
    price fork 0x09 data = some (gasCost data) := by
  simp [price, active]

/-- The table runs BLAKE2F at `0x09` and wraps its errors.

It assumes that the fork has a precompile at that address. -/
theorem run_eq {fork : Fork} (data : ByteArray) (gas : Nat)
    -- The fork has a precompile at `0x09`.
    (active : isPrecompile fork 0x09 = true) :
    run fork 0x09 data gas = some ((blake2f data gas).mapError .blake2f) := by
  simp [run, active]

/-- A call to `0x09` succeeds exactly when the fork is Istanbul or later and BLAKE2F succeeds.

The input is then 213 bytes, the gas covers the price, and the flag byte is `0` or `1`. -/
theorem run_eq_ok_iff (fork : Fork) (data : ByteArray) (gas : Nat) (out : ByteArray) :
    run fork 0x09 data gas = some (.ok out) ↔
      .istanbul ≤ fork ∧
      ∃ h : data.size = INPUT_BYTES, gasCost data ≤ gas ∧
        ∃ f, data.data.getD 212 0 = (if f then 1 else 0) ∧
          out = ⟨(compute ⟨data.data, h⟩ f).toArray⟩ := by
  by_cases hf : Fork.istanbul ≤ fork
  -- From Istanbul, the call is that of BLAKE2F, with its errors wrapped.
  · rw [run_eq data gas ((isPrecompile_iff fork).mpr hf), Option.some.injEq,
      Base.mapError_ok_iff, blake2f_eq_ok_iff]
    exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩
  -- Before Istanbul, the table has no precompile at `0x09`.
  · rw [run_eq_none_of_lt (address := 0x09) rfl (Nat.lt_of_not_le hf)]
    simp [hf]

/-- A call to `0x09` fails exactly when the fork is Istanbul or later and a BLAKE2F check fails. -/
theorem run_eq_error_iff (fork : Fork) (data : ByteArray) (gas : Nat) (e : PrecompileError) :
    -- The call fails with `e`, the error of the first failed check of length, gas and flag.
    run fork 0x09 data gas = some (.error e) ↔
      -- The fork is Istanbul or later.
      .istanbul ≤ fork ∧
      -- Either the input is not 213 bytes long, and the error carries its length.
      ((data.size ≠ INPUT_BYTES ∧ e = .blake2f (.invalidInputLength data.size)) ∨
        -- Or the input is 213 bytes long and the gas is less than the price.
        (data.size = INPUT_BYTES ∧ gas < gasCost data ∧
          -- The error then carries the price and the gas.
          e = .blake2f (.outOfGas (gasCost data) gas)) ∨
        -- Or the input is 213 bytes long and the gas is at least the price.
        (data.size = INPUT_BYTES ∧ gasCost data ≤ gas ∧
          -- The final-block flag, byte 212 of the input, is more than 1.
          (1 : UInt8) < data.data.getD 212 0 ∧
          -- The error then carries that flag byte.
          e = .blake2f (.invalidFlag (data.data.getD 212 0)))) := by
  by_cases hf : Fork.istanbul ≤ fork
  -- From Istanbul, each error of BLAKE2F gives one error of the table, and back.
  · rw [run_eq data gas ((isPrecompile_iff fork).mpr hf), Option.some.injEq,
      Base.mapError_eq_error_iff]
    constructor
    · rintro ⟨err, herr, rfl⟩
      rcases (blake2f_eq_error_iff data gas err).mp herr with
        ⟨hsize, rfl⟩ | ⟨hsize, hgas, rfl⟩ | ⟨hsize, hgas, hflag, rfl⟩
      · exact ⟨hf, Or.inl ⟨hsize, rfl⟩⟩
      · exact ⟨hf, Or.inr (Or.inl ⟨hsize, hgas, rfl⟩)⟩
      · exact ⟨hf, Or.inr (Or.inr ⟨hsize, hgas, hflag, rfl⟩)⟩
    · rintro ⟨-, cases⟩
      rcases cases with ⟨hsize, rfl⟩ | ⟨hsize, hgas, rfl⟩ | ⟨hsize, hgas, hflag, rfl⟩
      · exact ⟨_, (blake2f_eq_error_iff data gas _).mpr (Or.inl ⟨hsize, rfl⟩), rfl⟩
      · exact ⟨_, (blake2f_eq_error_iff data gas _).mpr (Or.inr (Or.inl ⟨hsize, hgas, rfl⟩)),
          rfl⟩
      · exact ⟨_, (blake2f_eq_error_iff data gas _).mpr
          (Or.inr (Or.inr ⟨hsize, hgas, hflag, rfl⟩)), rfl⟩
  -- Before Istanbul, the table has no precompile at `0x09`.
  · rw [run_eq_none_of_lt (address := 0x09) rfl (Nat.lt_of_not_le hf)]
    simp [hf]

end EthLib.Execution.Evm.Precompiles.Blake2f
