module

public import EthLib.Base.Address
public import EthLib.Base.Hash32
public import EthLib.Cryptography.Hash.Keccak

/-!
# `Transactions.SignedData`

The signed data of ERC-191, and the digest of a personal message that `eth_sign` signs.

Source: [ERC-191][erc], and `eth_sign` in [`src/eth/sign.yaml`][sign] of execution-apis.

[erc]: https://github.com/ethereum/ERCs/blob/8dd085d159cb123f545c272c0d871a5339550e79/ERCS/erc-191.md
[sign]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/sign.yaml
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base

/-- The signed data of ERC-191: `0x19`, the version, the version-specific data, then the data. -/
def signedData (version : UInt8) (versionData data : ByteArray) : ByteArray :=
  -- ERC-191, Specification: `0x19 <1 byte version> <version specific data> <data to sign>`.
  --
  -- The byte `0x19` is its own RLP encoding, so the signed data is never one RLP item.
  ByteArray.mk #[0x19, version] ++ versionData ++ data

/-- The signed data of version `0x00`: the data, bound to the address of its intended validator. -/
def intendedValidatorData (validator : Address) (data : ByteArray) : ByteArray :=
  -- ERC-191, Version `0x00`: `0x19 <0x00> <intended validator address> <data to sign>`.
  signedData 0x00 ⟨validator.toArray⟩ data

/-- The ASCII decimal digits of a number, most significant first, with no leading zero. -/
def decimalDigits (n : Nat) : ByteArray :=
  -- Each digit is the character `0` to `9`, whose code point is below 128, so it is one byte.
  ⟨((Nat.toDigits 10 n).map fun c => c.toNat.toUInt8).toArray⟩

/-- The signed data of version `0x45` of a personal message, which `eth_sign` hashes. -/
def personalMessage (message : ByteArray) : ByteArray :=
  -- ERC-191, Version `0x45`: `0x19`, then `E`, then `thereum Signed Message:\n` and the length.
  --
  -- The data to sign follows.
  --
  -- The length is written in decimal, as the example of the signing method shows.
  signedData 0x45 ("thereum Signed Message:\n".toUTF8 ++ decimalDigits message.size) message

/-- The digest of a personal message: the Keccak-256 hash of its signed data of version `0x45`.

`eth_sign` returns a signature of this digest by the key of the address it names. -/
def personalDigest (message : ByteArray) : Hash32 :=
  -- The signing method returns an EIP-191 signature over the provided data.
  Cryptography.Hash.Keccak.keccak256 (personalMessage message)

end EthLib.Execution.Transactions
