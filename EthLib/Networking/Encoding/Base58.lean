module

public import EthLib.Networking.Encoding.BaseX

/-!
# `Networking.Encoding.Base58`

The base58btc encoding of [the Base58 draft][draft], with the Bitcoin alphabet of its §2.

Each leading zero byte is one `1`, and the other bytes are one number in base 58.

The radix and the alphabet are the only parts of its own.

[draft]: https://datatracker.ietf.org/doc/html/draft-msporny-base58-03
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Base58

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

/-- The radix 58 and the alphabet of §2 of the draft. -/
def alphabet : BaseX.Alphabet :=
  ⟨58, by decide, encodeDigit, decodeDigit⟩

/-- The base58btc text of a byte string, §3 of the draft. -/
def encode (bytes : ByteArray) : String :=
  String.ofList (BaseX.encodeList alphabet bytes.data.toList)

/-- The byte string of a base58btc text, which inverts the encoding of §3.

Each leading `1` is a zero byte, and the other characters are a number in base 58. -/
def decode (text : String) : Except BaseX.BaseXError ByteArray := do
  let bytes ← BaseX.decodeList alphabet 0 text.toList
  return ⟨bytes.toArray⟩

end EthLib.Networking.Encoding.Base58
