module

public import EthLib.Execution.ErrorFormat
public import EthLib.Base.ByteOrder
public import EthLib.Cryptography.Secp256r1.Curve

/-!
# `Evm.Precompiles.P256Verify`

The P256VERIFY precompile at address `0x100`, from EIP-7951.

It checks an ECDSA signature over secp256r1, the curve of passkeys and secure enclaves.

An invalid input gives empty output, and the call fails only when the gas is below its price.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.P256Verify

open EthLib.Base (ByteOrder.ofBE)
open EthLib.Cryptography.Secp256r1

/-- The size of the call data, 160: the hash, `r`, `s`, `qx` and `qy`, 32 bytes each.

The input of the ABI of [EIP-7951][eip-7951] states it.

[eip-7951]: https://eips.ethereum.org/EIPS/eip-7951#input -/
def INPUT_BYTES : Nat := 160

/-- The price of every call, 6900 gas, by the gas schedule of [EIP-7951][eip-7951].

[eip-7951]: https://eips.ethereum.org/EIPS/eip-7951#gas-schedule -/
def GAS_P256VERIFY : Nat := 6900

/-- Why a P256VERIFY call fails. -/
inductive P256VerifyError where
  /-- The gas given was below the price. -/
  | outOfGas (cost gas : Nat)
  deriving DecidableEq, ErrorRepr

/-- The stable code of an error, one per constructor.

The code ignores the arguments of the constructor.

A new constructor takes a new code, so that each code keeps its meaning. -/
def P256VerifyError.code : P256VerifyError → UInt32
  | .outOfGas .. => 1

/-- The output for a valid signature: 1 as a 32-byte word, by the output of [EIP-7951][eip-7951].

[eip-7951]: https://eips.ethereum.org/EIPS/eip-7951#output -/
def VALID : ByteArray := ⟨(List.replicate 31 (0 : UInt8) ++ [1]).toArray⟩

/-- Whether the call data holds a valid signature, by the checks and the algorithm of EIP-7951. -/
def isValid (bytes : List UInt8) : Bool :=
  -- The input: `h`, `r`, `s`, `qx` and `qy`, 32 bytes each.
  let e := ByteOrder.ofBE (bytes.take 32)
  let r := ByteOrder.ofBE ((bytes.drop 32).take 32)
  let s := ByteOrder.ofBE ((bytes.drop 64).take 32)
  let qx := ByteOrder.ofBE ((bytes.drop 96).take 32)
  let qy := ByteOrder.ofBE (bytes.drop 128)
  -- Check 3: `0 <= qx < p` and `0 <= qy < p`.
  if hx : qx < Fp.modulus then
    if hy : qy < Fp.modulus then
      -- Check 5: `(qx, qy)` is not `(0, 0)`, the encoding of the point at infinity.
      --
      -- The verification runs check 2 on `r` and `s`, then check 4 on the curve equation.
      --
      -- Then `s1 = s^(-1) (mod n)`, `R' = (h * s1) * G + (r * s1) * (qx, qy)`.
      --
      -- It fails if `R'` is the point at infinity; else it succeeds just when `R'.x = r (mod n)`.
      !(qx = 0 ∧ qy = 0) && verify (.affine ⟨qx, hx⟩ ⟨qy, hy⟩) e r s
    else false
  else false

/-- The call: the gas is charged first, then the call data is checked. -/
def p256Verify (data : ByteArray) (gas : Nat) : Except P256VerifyError ByteArray :=
  -- Gas Schedule: `6900` gas, the same on every input.
  if gas < GAS_P256VERIFY then .error (.outOfGas GAS_P256VERIFY gas)
  -- Check 1: the input must be exactly `160` bytes, else the output is empty.
  else if data.size ≠ INPUT_BYTES then .ok .empty
  -- A valid signature returns `1` as a 32-byte word, and anything else the empty output.
  else if isValid data.data.toList then .ok VALID
  else .ok .empty

end EthLib.Execution.Evm.Precompiles.P256Verify
