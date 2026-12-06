module

public import EthLib.Consensus.Preset
public import EthLib.Serialization.Ssz.Typed.Collections

/-!
# `Consensus.Xmss`

From PQ, leanXMSS signs the messages of the beacon chain that BLS signed.

A STARK proof shows the signatures of many attestations at once, in place of an aggregate.

The specification holds the bytes of keys, signatures and proofs.

It takes both checks as an argument, since it cannot import leanVM's definitions.

Those import Mathlib and VCVio, which no specification imports.

[EIP-8530][eip-8530] specifies the change.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The bytes of a leanXMSS signature, of one tree of height 32.

leanVM's [leanXMSS][xmss] fixes this size.

[xmss]: https://github.com/leanEthereum/leanVM/blob/a40855fdad6122155d200b776e59119016c0d8a8/formal/Statement/LeanXmss.lean -/
def XMSS_SIGNATURE_SIZE : UInt64 := 1556

/-- A leanXMSS public key: the 16-byte Merkle root, then the 16-byte public parameter.

The type names the role of the bytes, not their validity as a key. -/
structure XMSSPubkey where
  /-- The 32 bytes of the key. -/
  bytes : Vector UInt8 32
deriving DecidableEq, Repr, Inhabited

/-- A leanXMSS public key is a `Bytes32` in SSZ. -/
instance : SszType XMSSPubkey := .wrapper XMSSPubkey.mk XMSSPubkey.bytes

/-- A leanXMSS signature, as its bytes.

Every string of this length reads as a signature, at the leaf index that it carries. -/
abbrev XMSSSignature := Vector UInt8 XMSS_SIGNATURE_SIZE.toNat

/-- A leanXMSS signature has a nonzero number of bytes, which the laws of a byte vector need. -/
instance : NeZero XMSS_SIGNATURE_SIZE.toNat := ⟨by decide⟩

/-- A STARK proof of the leanXMSS signatures of attestations, as its bytes. -/
abbrev AttestationProof (preset : Preset) := SszList UInt8 preset.MAX_STARK_PROOF_SIZE.toNat

/-- Keys that signed one message, as a STARK proof states them. -/
structure XMSSAggregateStatement where
  /-- The keys, in order. -/
  pubkeys : Array XMSSPubkey
  /-- The message that each key signed. -/
  message : Bytes32
  deriving DecidableEq, Repr

/-- The checks of leanXMSS signatures and of their STARK proofs, which the beacon chain runs. -/
structure XMSSChecks where
  /-- Whether a signature is one of a message by a key, at the leaf that the signature carries.

  It accepts any leaf: a rule that restricts the leaf checks it apart. -/
  verify : XMSSPubkey → Bytes32 → XMSSSignature → Bool
  /-- Whether the bytes of a proof prove a signature for each statement and each of its keys.

  Each such signature should be one of the message of its statement.

  A STARK proves a set of claims of keys on messages, so the order and repeats may not matter.

  The structure does not tie this check to the first. -/
  verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool

/-- Checks that reject every signature and every proof.

A chain before PQ carries no leanXMSS signature, so its checks may reject them all. -/
def XMSSChecks.rejectAll : XMSSChecks where
  verify _ _ _ := false
  verifyAggregates _ _ := false

/-- Checks that accept every signature and every proof.

Test vectors use them for the cases that carry placeholder signatures and proofs. -/
def XMSSChecks.acceptAll : XMSSChecks where
  verify _ _ _ := true
  verifyAggregates _ _ := true

/-- The leanXMSS steps of an honest node: it signs, proves signatures and merges STARK proofs.

The specification takes them as an argument, as it takes the checks. -/
structure XMSSProver where
  /-- The signature of a message by a secret key, at a leaf of its tree. -/
  sign : Bytes32 → UInt64 → Bytes32 → XMSSSignature
  /-- A proof of signatures for statements: for each statement, one for each key, in order. -/
  proveAggregates : Array XMSSAggregateStatement → Array (Array XMSSSignature) → ByteArray
  /-- One proof of the union of the claims that some proofs prove. -/
  mergeProofs : Array ByteArray → ByteArray

/-- The prover that signs with zero bytes, and proves and merges into no bytes.

It is for code that checks no leanXMSS signature, such as the duties of a chain before PQ. -/
def XMSSProver.zero : XMSSProver where
  sign _ _ _ := default
  proveAggregates _ _ := .empty
  mergeProofs _ := .empty

end EthLib.Consensus
