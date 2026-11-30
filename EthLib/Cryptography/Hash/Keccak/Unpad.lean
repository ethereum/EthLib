module

public import EthLib.Cryptography.Hash.Keccak

/-!
# `Hash.Keccak.Unpad`

The message of a byte string padded as Keccak pads, with [FIPS 202][fips202] §5.1, Algorithm 9.

Keccak-256 applies that padding, pad10*1, with no domain suffix, unlike SHA-3.

It is the multi-rate padding of [the Keccak reference][keccak], §1.1.2, Definition 1.

It depends only on the length of the message and on the rate.

It appends a 1 bit, the fewest 0 bits, and a last 1 bit, up to a whole number of blocks.

So the end of a padded string shows where its message stops.

[fips202]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
[keccak]: https://keccak.team/files/Keccak-reference-3.0.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The number of padding bytes at the end of a padded byte string.

On a string that is not padded, it is only a candidate, possibly above the size of the string.

Unpadding checks it. -/
def trailingPaddingSize (padded : ByteArray) : Nat :=
  match padded.toList.reverse with
  -- A last byte `0x81` holds both 1 bits, and is then the whole padding.
  | 0x81 :: _ => 1
  -- Otherwise the padding is a byte `0x01`, zero bytes, and a last byte `0x80`.
  | _ :: rest => (rest.takeWhile (· = 0)).length + 2
  -- An empty string has no padding.
  | [] => 0

/-- The message that pads to this byte string at a rate of `rate` bytes, if any.

Keccak needs a positive rate: at rate 0, only the empty string unpads. -/
def unpad (rate : Nat) (padded : ByteArray) : Option ByteArray :=
  -- Strip the padding read from the end.
  let msg := padded.extract 0 (padded.size - trailingPaddingSize padded)
  -- Keep the rest only when it pads back to the string.
  if pad rate msg = padded then some msg else none

end EthLib.Cryptography.Hash.Keccak
