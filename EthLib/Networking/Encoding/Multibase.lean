module

public import EthLib.Base.Hex
public import EthLib.Networking.Encoding.Base32
public import EthLib.Networking.Encoding.Base36
public import EthLib.Networking.Encoding.Base58

/-!
# `Networking.Encoding.Multibase`

Text whose first character, from the [multibase table][table], names the base of the rest.

EthLib reads and writes the final bases base16, base32 and base58btc, and base36, in each case.

The table names the case that a prefix writes.

Its [test vectors][case] read base16, base32 and base36 in either case after either prefix.

Any other prefix of the table is refused as unsupported.

[table]: https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/multibase.csv
[case]: https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/tests/case_insensitivity.csv
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Multibase

open EthLib.Base

/-- A base of the table that EthLib reads and writes. -/
inductive Base where
  /-- Hexadecimal in lowercase, prefix `f`. -/
  | base16
  /-- Hexadecimal in uppercase, prefix `F`. -/
  | base16upper
  /-- The base32 of RFC 4648 in lowercase, without padding, prefix `b`. -/
  | base32
  /-- The base32 of RFC 4648 in uppercase, without padding, prefix `B`. -/
  | base32upper
  /-- Base36 in lowercase, prefix `k`. -/
  | base36
  /-- Base36 in uppercase, prefix `K`. -/
  | base36upper
  /-- Base58 with the Bitcoin alphabet, prefix `z`. -/
  | base58btc
  deriving Repr, DecidableEq

/-- The prefix of a base, from the table. -/
def Base.prefixChar : Base → Char
  | .base16 => 'f'
  | .base16upper => 'F'
  | .base32 => 'b'
  | .base32upper => 'B'
  | .base36 => 'k'
  | .base36upper => 'K'
  | .base58btc => 'z'

/-- The characters of a byte string in a base, without the prefix. -/
def encodeData : Base → List UInt8 → List Char
  -- Two hex digits per byte, the high digit first.
  | .base16, bytes => bytes.flatMap byteHexDigits
  | .base16upper, bytes => (bytes.flatMap byteHexDigits).map Char.toUpper
  -- The alphabet of RFC 4648 is uppercase.
  | .base32, bytes => (Base32.encodeList bytes).map Char.toLower
  | .base32upper, bytes => Base32.encodeList bytes
  -- The alphabet of base36 is lowercase.
  | .base36, bytes => BaseX.encodeList Base36.alphabet bytes
  | .base36upper, bytes => (BaseX.encodeList Base36.alphabet bytes).map Char.toUpper
  | .base58btc, bytes => BaseX.encodeList Base58.alphabet bytes

/-- The text of a byte string in a base: its prefix, then the characters of the bytes. -/
def encode (base : Base) (bytes : List UInt8) : List Char :=
  base.prefixChar :: encodeData base bytes

/-- The prefixes of the table that name an encoding, in its order; the reserved ones are not. -/
def tablePrefixes : List Char :=
  ['0', '7', '9', 'f', 'F', 'v', 'V', 't', 'T', 'b', 'B', 'c', 'C', 'h', 'k', 'K', 'R', 'z', 'Z',
    'm', 'M', 'u', 'U', 'p', Char.ofNat 0x1F680]

/-- Why a text is not multibase that EthLib reads.

A position counts the characters of the text from 0, the prefix included. -/
inductive MultibaseError where
  /-- The text is empty, or its first character is no prefix of the table. -/
  | notMultibase
  /-- The prefix names an encoding of the table that EthLib does not read. -/
  | unsupported (pre : Char)
  /-- The text after `f` or `F` is not an even number of hex digits. -/
  | base16
  /-- The text after `b` or `B` is not base32. -/
  | base32 (error : Base32.Base32Error)
  /-- The text after `k` or `K` is not base36. -/
  | base36 (error : BaseX.BaseXError)
  /-- The text after `z` is not base58btc. -/
  | base58 (error : BaseX.BaseXError)
  deriving Repr, DecidableEq

/-- The bytes of a multibase text. -/
def decode : List Char → Except MultibaseError (List UInt8)
  -- Hex digits of either case.
  | 'f' :: data | 'F' :: data =>
    match hexBytes? data with
    | some bytes => .ok bytes.data.toList
    | none => .error .base16
  -- Base32 of either case, raised to the uppercase alphabet.
  | 'b' :: data | 'B' :: data => (Base32.decodeList 1 (data.map Char.toUpper)).mapError .base32
  -- Base36 of either case, lowered to the lowercase alphabet.
  | 'k' :: data | 'K' :: data =>
    (BaseX.decodeList Base36.alphabet 1 (data.map Char.toLower)).mapError .base36
  -- Base58btc, whose alphabet has both cases.
  | 'z' :: data => (BaseX.decodeList Base58.alphabet 1 data).mapError .base58
  -- Another prefix of the table is unsupported, and any other character is no prefix.
  | pre :: _ => .error (if pre ∈ tablePrefixes then .unsupported pre else .notMultibase)
  | [] => .error .notMultibase

end EthLib.Networking.Encoding.Multibase
