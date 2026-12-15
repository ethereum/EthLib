module

/-!
# `Base.Hex`

Bytes and numbers written as hex digits, and bytes read back from them.
-/

@[expose] public section

namespace EthLib.Base

/-- The sixteen hex digits in lowercase, in order of value. -/
def hexAlphabet : Array Char :=
  #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

/-- The lowercase hex digit of a value below sixteen. -/
def hexDigitChar (n : Fin 16) : Char :=
  hexAlphabet[n]

/-- The two lowercase hex digits of a byte, high digit first. -/
def byteHexDigits (byte : UInt8) : List Char :=
  -- The high digit is the byte over 16, below 16 since a byte is below 256.
  [hexDigitChar ⟨byte.toNat / 16, by have := byte.toNat_lt; omega⟩,
    -- The low digit is the remainder.
    hexDigitChar ⟨byte.toNat % 16, by omega⟩]

/-- Bytes as lowercase hex digits behind `0x`, two digits per byte. -/
def hexString (bytes : List UInt8) : String :=
  -- Each byte appends its two digits to the text so far.
  bytes.foldl (init := "0x") fun text byte => (byteHexDigits byte).foldl String.push text

/-- A number as lowercase hex digits behind `0x`, padded with zeros to at least `width` digits. -/
def hexNat (width value : Nat) : String :=
  -- The digits of the number, most significant first, with no leading zero, and `0` for zero.
  let digits := Nat.toDigits 16 value
  -- Zeros fill the digits up to the width.
  --
  -- A number with more digits than the width keeps all of them, with no zero added.
  "0x" ++ String.ofList (List.replicate (width - digits.length) '0' ++ digits)

/-- The value of one hex digit, if the character is one, with uppercase only when allowed. -/
def hexValue? (c : Char) (upper : Bool := true) : Option UInt8 :=
  -- A decimal digit is worth 0 to 9.
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  -- A lowercase letter is worth 10 to 15.
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  -- An uppercase letter counts only when the caller allows that case.
  else if upper ∧ 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  -- Any other character is not a hex digit.
  else none

/-- The bytes so far, then one byte per pair of hex digits, if all are digits and paired. -/
def hexBytesFrom? : List Char → ByteArray → Option ByteArray
  -- No digit is left, so the bytes are complete.
  | [], out => some out
  -- A character without its pair means an odd count, which holds no whole byte.
  | [_], _ => none
  -- Two digits make one byte, and a character that is not a digit fails the read.
  | high :: low :: rest, out => do
    -- The recursive call is the last step, so it compiles to a loop.
    --
    -- Long inputs then do not grow the stack.
    hexBytesFrom? rest (out.push (16 * (← hexValue? high) + (← hexValue? low)))

/-- The bytes that a run of hex digits holds, with no `0x` marker. -/
def hexBytes? (digits : List Char) : Option ByteArray :=
  hexBytesFrom? digits .empty

end EthLib.Base
