module

public import EthLib.Base.U256

/-!
# `Base.Address`

The 20-byte address of an account, in `B_20` by section 4.1 of the [Yellow Paper][paper].

The Yellow Paper is the Shanghai version.

[paper]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Base

/-- An address: exactly 20 bytes.

Lean core orders addresses byte by byte, from the first byte, with a lawful linear order. -/
abbrev Address := Vector UInt8 20

/-- The number that an address encodes: its 20 bytes read big-endian, so below 2^160. -/
def Address.toNat (a : Address) : Nat := ByteOrder.ofBE a.toList

/-- The address that a 160-bit number spells, the most significant byte first.

A larger number keeps only its value modulo 2^160. -/
def Address.ofNat (n : Nat) : Address := ByteOrder.toBE 20 n

/-- The word of an address: its 20 bytes after 12 zero bytes, read big-endian.

The opening of Appendix H of the Yellow Paper converts an address to a word this way.

Twenty bytes write a value below 2^160, so the reduction modulo 2^256 never applies. -/
def Address.toU256 (a : Address) : U256 := BitVec.ofNat 256 a.toNat

/-- The address in a 32-byte hash: its last 20 bytes.

The Yellow Paper takes `B_{96..255}` of a Keccak-256 hash.

Section 7 does so for a new contract, and Appendix F for a public key. -/
def Address.ofHash (hash : Vector UInt8 32) : Address :=
  -- `B_{96..255}`: bytes 12 to 31 of the hash are its bits 96 to 255.
  hash.drop 12

/-- The address in a word: the last 20 of its 32 big-endian bytes.

The opening of Appendix H of the Yellow Paper converts a word to an address this way.

The first 12 bytes are dropped, so the address is the word modulo 2^160. -/
def toAddressMasked (w : U256) : Address := (U256.toBeBytes w).drop 12

end EthLib.Base
