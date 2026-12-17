module

public import EthLib.Base.ByteOrder

/-!
# `Networking.Encoding.Base58`

The base58btc encoding of [the Base58 draft][draft], with the Bitcoin alphabet of its §2.

Each leading zero byte is one `1`, and the other bytes are one number in base 58.

[draft]: https://datatracker.ietf.org/doc/html/draft-msporny-base58-03
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Base58

open EthLib.Base

/-- Why the base58 decoder refused its input. -/
inductive Base58Error where
  /-- The character `c` at `position`, counted from 0, is outside the alphabet. -/
  | invalidChar (position : Nat) (c : Char)
  deriving Repr, DecidableEq

/-- The character of a digit below 58, from Table 1 of §2 of the draft.

The alphabet is `123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz`, value 0 first.

It has no `0`, `I`, `O` or `l`, so each run of letters or digits is a range of code points. -/
def encodeDigit (v : Nat) : Char :=
  -- `0` to `8` are `1` to `9`.
  if v < 9 then Char.ofNat ('1'.toNat + v)
  -- `9` to `16` are `A` to `H`.
  else if v < 17 then Char.ofNat ('A'.toNat + (v - 9))
  -- `17` to `21` are `J` to `N`.
  else if v < 22 then Char.ofNat ('J'.toNat + (v - 17))
  -- `22` to `32` are `P` to `Z`.
  else if v < 33 then Char.ofNat ('P'.toNat + (v - 22))
  -- `33` to `43` are `a` to `k`.
  else if v < 44 then Char.ofNat ('a'.toNat + (v - 33))
  -- `44` to `57` are `m` to `z`.
  else Char.ofNat ('m'.toNat + (v - 44))

/-- The value of a character of the alphabet, or `none` for any other character. -/
def decodeDigit (c : Char) : Option Nat :=
  let n := c.toNat
  -- `1` to `9` are the values 0 to 8.
  if '1'.toNat ≤ n ∧ n ≤ '9'.toNat then some (n - '1'.toNat)
  -- `A` to `H` are the values 9 to 16.
  else if 'A'.toNat ≤ n ∧ n ≤ 'H'.toNat then some (n - 'A'.toNat + 9)
  -- `J` to `N` are the values 17 to 21.
  else if 'J'.toNat ≤ n ∧ n ≤ 'N'.toNat then some (n - 'J'.toNat + 17)
  -- `P` to `Z` are the values 22 to 32.
  else if 'P'.toNat ≤ n ∧ n ≤ 'Z'.toNat then some (n - 'P'.toNat + 22)
  -- `a` to `k` are the values 33 to 43.
  else if 'a'.toNat ≤ n ∧ n ≤ 'k'.toNat then some (n - 'a'.toNat + 33)
  -- `m` to `z` are the values 44 to 57.
  else if 'm'.toNat ≤ n ∧ n ≤ 'z'.toNat then some (n - 'm'.toNat + 44)
  else none

/-- The digits of a number in base 58, the highest first; zero has none. -/
def digits (n : Nat) : List Char :=
  if n = 0 then []
  -- The digits of `n / 58`, then the lowest digit `n % 58`.
  else digits (n / 58) ++ [encodeDigit (n % 58)]
termination_by n
decreasing_by omega

/-- The number that a list of characters writes after `acc`, the first character the highest.

The first character is at position `start` of the text. -/
def value (start acc : Nat) : List Char → Except Base58Error Nat
  | [] => return acc
  | c :: rest => do
    -- A character outside the alphabet fails, with its position.
    let some v := decodeDigit c | throw (.invalidChar start c)
    -- Append the digit `v` in base 58.
    value (start + 1) (acc * 58 + v) rest

/-- The characters of a byte string, §3 of the draft. -/
def encodeList (bytes : List UInt8) : List Char :=
  -- Step 1: each leading zero byte is counted, and the count is written as that many `1`.
  List.replicate (bytes.takeWhile (· == 0)).length '1'
    -- Steps 2 to 4: the bytes after them, as one big-endian number, written in base 58.
    ++ digits (ByteOrder.ofBE (bytes.dropWhile (· == 0)))

/-- The bytes of a list of characters, which inverts the encoding of §3.

Each leading `1` is a zero byte, and the other characters are a number in base 58.

That number is written in big-endian bytes, with no leading zero byte. -/
def decodeList (chars : List Char) : Except Base58Error (List UInt8) := do
  -- Each leading `1`, the digit 0, is one zero byte.
  let ones := (chars.takeWhile (· == '1')).length
  -- The other characters are one number, the highest digit first.
  let n ← value ones 0 (chars.dropWhile (· == '1'))
  -- That number in big-endian bytes, the fewest that hold it, after the zero bytes.
  return List.replicate ones 0 ++ (ByteOrder.toBE (ByteOrder.byteLength n) n).toList

/-- The base58btc text of a byte string. -/
def encode (bytes : ByteArray) : String :=
  String.ofList (encodeList bytes.data.toList)

/-- The byte string of a base58btc text.

Every text of the alphabet decodes, and the encoder writes it back. -/
def decode (text : String) : Except Base58Error ByteArray := do
  let bytes ← decodeList text.toList
  return ⟨bytes.toArray⟩

end EthLib.Networking.Encoding.Base58
