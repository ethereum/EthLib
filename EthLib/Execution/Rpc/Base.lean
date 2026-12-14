module

public import EthLib.Serialization.JsonRpc
public import EthLib.Base.ByteOrder
public import EthLib.Base.Hash32
public import EthLib.Base.U256

/-!
# `Execution.Rpc.Base`

The base types of the execution JSON-RPC API that the shared JSON-RPC readers do not define.

A fixed byte string, such as `bytes4` or `hash32`, has exactly two lowercase digits per byte.

Source: [`base-types.yaml`][types], at commit `1ca0818` of execution-apis: the type patterns.

[types]: https://github.com/ethereum/execution-apis/blob/1ca0818569467cff85b7f41372f22e728d5daa14/src/schemas/base-types.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc

/-- A byte: one or two lowercase hex digits, where a leading zero is allowed. -/
def byte (what : String) (j : Json) : Read UInt8 := do
  -- The schema: one or two lowercase hex digits behind 0x, so 0x5 and 0x05 are both the byte 5.
  let digits ← hexDigits what j
  if digits.size = 0 ∨ digits.size > 2 then reject s!"{what}: not one or two hex digits" else
  let mut value : UInt8 := 0
  for c in digits do
    match asciiHexValue false c with
    | some d => value := 16 * value + d
    | none => reject s!"{what}: not a hex digit"
  return value

/-- A byte as JSON: the hex digits of its value, without a leading zero. -/
def byteJson (b : UInt8) : Json := quantityJson b.toNat

/-- A 32-bit number. -/
def uint32 (what : String) (j : Json) : Read UInt32 :=
  -- The schema: a quantity below `2^32`.
  return (← quantity what 32 j).toUInt32

/-- A 256-bit number. -/
def uint256 (what : String) (j : Json) : Read U256 :=
  -- The schema: a quantity below `2^256`.
  return BitVec.ofNat 256 (← quantity what 256 j)

/-- A number in decimal digits, without leading zeros. -/
def uintDecimal (what : String) : Json → Read Nat
  -- The schema: decimal digits in a string, without 0x and without leading zeros.
  | .str s => do
    let digits := s.toUTF8
    if digits.size = 0 then reject s!"{what}: no digits" else
    if digits.size > 1 ∧ digits[0]? = some 48 then reject s!"{what}: leading zero" else
    let mut value := 0
    for c in digits do
      if 48 ≤ c ∧ c ≤ 57 then value := 10 * value + (c - 48).toNat
      else reject s!"{what}: not a decimal digit"
    return value
  | _ => reject s!"{what}: not a string"

/-- A number as JSON in decimal digits, without leading zeros. -/
def uintDecimalJson (n : Nat) : Json := .str (String.ofList (Nat.toDigits 10 n))

/-- The answer of a method that finds nothing: the JSON `null`. -/
def notFound : Json := .null

/-- The mantissa and places of `digits * 10^-places` without the trailing zeros of its fraction.

The integer part keeps its zeros: the places stop at zero. -/
def dropTrailingZeros (digits places : Nat) : Nat × Nat :=
  match places with
  | 0 => (digits, 0)
  -- A last digit of zero leaves the value unchanged with one place fewer.
  | places + 1 => if digits % 10 = 0 then dropTrailingZeros (digits / 10) places
    else (digits, places + 1)

/-- The ratio `num / den` as a JSON number, rounded down to `places` places, no trailing zero.

A numerator above the denominator counts as the denominator, so the number lies from 0 to 1.

A denominator of 0 gives 0. -/
def ratioJson (places num den : Nat) : Json :=
  -- The schema: a number from 0 to 1, with no count of digits, so the count is a parameter.
  let digits := min num den * 10 ^ places / den
  -- The writer keeps every place, so the trailing zeros go first.
  --
  -- One half is `0.5`, and 0 and 1 have no point.
  let (mantissa, exponent) := dropTrailingZeros digits places
  .num ⟨(mantissa : Nat), exponent⟩

/-- Four bytes. -/
def bytes4 (what : String) (j : Json) : Read (Vector UInt8 4) := fixedBytes what 4 j

/-- Eight bytes. -/
def bytes8 (what : String) (j : Json) : Read (Vector UInt8 8) := fixedBytes what 8 j

/-- Sixteen bytes. -/
def bytes16 (what : String) (j : Json) : Read (Vector UInt8 16) := fixedBytes what 16 j

/-- Thirty-two bytes. -/
def bytes32 (what : String) (j : Json) : Read (Vector UInt8 32) := fixedBytes what 32 j

/-- Forty-eight bytes. -/
def bytes48 (what : String) (j : Json) : Read (Vector UInt8 48) := fixedBytes what 48 j

/-- Sixty-five bytes. -/
def bytes65 (what : String) (j : Json) : Read (Vector UInt8 65) := fixedBytes what 65 j

/-- Ninety-six bytes. -/
def bytes96 (what : String) (j : Json) : Read (Vector UInt8 96) := fixedBytes what 96 j

/-- Two hundred and fifty-six bytes. -/
def bytes256 (what : String) (j : Json) : Read (Vector UInt8 256) := fixedBytes what 256 j

/-- A storage slot: at most 64 lowercase hex digits, read as a number on 32 big-endian bytes. -/
def bytesMax32 (what : String) (j : Json) : Read Bytes32 := do
  -- The schema: at most 64 lowercase hex digits, an odd count and leading zeros included.
  let digits ← hexDigits what j
  if digits.size > 64 then reject s!"{what}: more than 64 hex digits" else
  let mut value := 0
  for c in digits do
    match asciiHexValue false c with
    | some d => value := 16 * value + d.toNat
    | none => reject s!"{what}: not a hex digit"
  return Base.ByteOrder.toBE 32 value

/-- A hash of 32 bytes. -/
def hash32 (what : String) (j : Json) : Read Hash32 := fixedBytes what 32 j

end EthLib.Execution.Rpc
