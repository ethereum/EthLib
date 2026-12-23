module

public import EthLib.Base.Bytes

/-!
# `Xmss.Types`

The bytes of a leanXMSS public key, a padded message and a signature.

The module imports no part of the scheme, so a type that names a key does not import leanVM.

[EIP-8530][eip-8530] gives the beacon chain these keys and signatures.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- The bytes of a leanXMSS signature, of one tree of height 32.

leanVM's [leanXMSS][xmss] fixes this size.

[xmss]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean -/
def XMSS_SIGNATURE_SIZE : UInt64 := 2264

/-- The bytes of a leanXMSS public key.

leanVM's [leanXMSS][xmss] fixes this size.

[xmss]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean -/
abbrev XMSS_PUBKEY_SIZE : Nat := 40

/-- A leanXMSS public key: the 20-byte public parameter, then the 20-byte Merkle root.

The type names the role of the bytes, not their validity as a key. -/
structure XMSSPubkey where
  /-- The bytes of the key. -/
  bytes : Vector UInt8 XMSS_PUBKEY_SIZE
deriving DecidableEq, Repr, Inhabited

/-- The 40 bytes that leanXMSS signs for 32 bytes: those bytes, then eight zero bytes.

A signing root and a Keccak-256 digest are 32 bytes, so both are padded. -/
def padToMessage (root : Bytes32) : Bytes40 :=
  root ++ (Vector.replicate 8 0 : Vector UInt8 8)

/-- A leanXMSS signature, as its bytes.

Every string of this length reads as a signature, at the leaf index that it carries. -/
abbrev XMSSSignature := Vector UInt8 XMSS_SIGNATURE_SIZE.toNat

/-- A leanXMSS signature has a nonzero number of bytes, which the laws of a byte vector need. -/
instance : NeZero XMSS_SIGNATURE_SIZE.toNat := ⟨by decide⟩

end EthLib.Cryptography.Xmss
