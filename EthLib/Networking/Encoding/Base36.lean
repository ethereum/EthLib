module

public import EthLib.Networking.Encoding.BaseX

/-!
# `Networking.Encoding.Base36`

The base36 of [multibase][base36], with the digits `0` to `9`, then `a` to `z`.

Each leading zero byte is one `0`, and the other bytes are one number in base 36.

The digit reader takes lowercase only; multibase lowers a text before it reads it.

[base36]: https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/rfcs/Base36.md
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Base36

/-- The lowercase character of a digit below 36. -/
def encodeDigit (v : Nat) : Char :=
  -- `0` to `9` are the decimal digits.
  if v < 10 then Char.ofNat ('0'.toNat + v)
  -- `10` to `35` are `a` to `z`.
  else Char.ofNat ('a'.toNat + (v - 10))

/-- The value of a lowercase character of the alphabet, or `none` for any other character. -/
def decodeDigit (c : Char) : Option Nat :=
  let n := c.toNat
  -- `0` to `9` are the values 0 to 9.
  if '0'.toNat ≤ n ∧ n ≤ '9'.toNat then some (n - '0'.toNat)
  -- `a` to `z` are the values 10 to 35.
  else if 'a'.toNat ≤ n ∧ n ≤ 'z'.toNat then some (n - 'a'.toNat + 10)
  else none

/-- The radix 36 and its lowercase alphabet. -/
def alphabet : BaseX.Alphabet :=
  { radix := 36, two_le_radix := by decide, encodeDigit, decodeDigit }

end EthLib.Networking.Encoding.Base36
