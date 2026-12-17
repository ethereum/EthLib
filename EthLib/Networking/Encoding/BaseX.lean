module

public import EthLib.Base.ByteOrder

/-!
# `Networking.Encoding.BaseX`

Byte strings written as one big number in a radix, with one zero digit for each leading zero byte.

The encoding of §3 of [the Base58 draft][draft] has this form, and so has [base36][base36].

Each base fixes only its radix and its alphabet.

[draft]: https://datatracker.ietf.org/doc/html/draft-msporny-base58-03
[base36]: https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/rfcs/Base36.md
-/

@[expose] public section

namespace EthLib.Networking.Encoding.BaseX

open EthLib.Base

/-- A radix of at least 2, and the characters of its digits. -/
structure Alphabet where
  /-- The number of digits. -/
  radix : Nat
  /-- A radix of 0 or 1 writes no number. -/
  two_le_radix : 2 ≤ radix
  /-- The character of a digit below the radix. -/
  encodeDigit : Nat → Char
  /-- The digit of a character, or `none` for a character outside the alphabet. -/
  decodeDigit : Char → Option Nat

/-- Why a decoder refused its input. -/
inductive BaseXError where
  /-- The character `c` at `position`, counted from 0, is outside the alphabet. -/
  | invalidChar (position : Nat) (c : Char)
  deriving Repr, DecidableEq

/-- The digits of a number, the highest first, in front of `acc`; zero has none.

Each step puts the lowest digit in front, so the work is linear in the number of digits. -/
def digitsOnto (A : Alphabet) (n : Nat) (acc : List Char) : List Char :=
  if n = 0 then acc
  -- The lowest digit `n % radix` goes in front, then the digits of `n / radix` go before it.
  else digitsOnto A (n / A.radix) (A.encodeDigit (n % A.radix) :: acc)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) A.two_le_radix

/-- The digits of a number, the highest first; zero has none. -/
def digits (A : Alphabet) (n : Nat) : List Char :=
  digitsOnto A n []

/-- The number that a list of characters writes after `acc`, the first character the highest.

The first character is at position `start` of the text. -/
def value (A : Alphabet) (start acc : Nat) : List Char → Except BaseXError Nat
  | [] => return acc
  | c :: rest => do
    -- A character outside the alphabet fails, with its position.
    let some v := A.decodeDigit c | throw (.invalidChar start c)
    -- Append the digit `v` in the radix.
    value A (start + 1) (acc * A.radix + v) rest

/-- The characters of a byte string, §3 of the Base58 draft in any radix. -/
def encodeList (A : Alphabet) (bytes : List UInt8) : List Char :=
  -- Step 1: each leading zero byte is counted, and the count is written as that many zero digits.
  List.replicate (bytes.takeWhile (· == 0)).length (A.encodeDigit 0)
    -- Steps 2 to 4: the bytes after them, as one big-endian number, written in the radix.
    ++ digits A (ByteOrder.ofBE (bytes.dropWhile (· == 0)))

/-- The bytes of a list of characters, which inverts the encoding.

The first character is at position `start` of the text.

Each leading zero digit is a zero byte, and the other characters are a number in the radix.

That number is written in big-endian bytes, with no leading zero byte. -/
def decodeList (A : Alphabet) (start : Nat) (chars : List Char) :
    Except BaseXError (List UInt8) := do
  -- Each leading zero digit is one zero byte.
  let zeros := (chars.takeWhile (· == A.encodeDigit 0)).length
  -- The other characters are one number, the highest digit first.
  let n ← value A (start + zeros) 0 (chars.dropWhile (· == A.encodeDigit 0))
  -- That number in big-endian bytes, the fewest that hold it, after the zero bytes.
  return List.replicate zeros 0 ++ (ByteOrder.toBE (ByteOrder.byteLength n) n).toList

end EthLib.Networking.Encoding.BaseX
