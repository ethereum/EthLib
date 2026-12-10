module

public import EthLib.Base.Bytes
public import EthLib.Cryptography.Xmss.Types

/-!
# `Xmss.Checks`

The checks of leanXMSS signatures and of STARK proofs of many of them, and the steps of a prover.

A STARK proof shows the signatures of many keys at once, in place of an aggregate.

A specification takes the checks and the prover as an argument, since it cannot import leanVM.

leanVM's definitions import Mathlib and VCVio, which no specification imports.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- The 36 bytes that leanXMSS signs for a 32-byte root: the root, then four zero bytes.

A signing root and the message of a proof of possession are 32 bytes, so both are padded. -/
def padToMessage (root : Bytes32) : Bytes36 :=
  root ++ (Vector.replicate 4 0 : Vector UInt8 4)

/-- Keys that signed one message, as a STARK proof states them. -/
structure XMSSAggregateStatement where
  /-- The keys, in order. -/
  pubkeys : Array XMSSPubkey
  /-- The message that each key signed. -/
  message : Bytes36
  deriving DecidableEq, Repr

/-- The checks of leanXMSS signatures and of their STARK proofs. -/
structure XMSSChecks where
  /-- Whether a signature is one of a message by a key, at the leaf that the signature carries.

  It accepts any leaf: a rule that restricts the leaf checks it apart. -/
  verify : XMSSPubkey → Bytes36 → XMSSSignature → Bool
  /-- Whether the bytes of a proof prove a signature for each statement and each of its keys.

  Each such signature should be one of the message of its statement.

  A STARK proves a set of claims of keys on messages, so the order and repeats may not matter.

  The structure does not tie this check to the first. -/
  verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool

/-- Checks that reject every signature and every proof.

They suit code that carries no leanXMSS signature. -/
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
  sign : Bytes32 → UInt64 → Bytes36 → XMSSSignature
  /-- A proof of signatures for statements: for each statement, one for each key, in order. -/
  proveAggregates : Array XMSSAggregateStatement → Array (Array XMSSSignature) → ByteArray
  /-- One proof of the union of the claims that some proofs prove. -/
  mergeProofs : Array ByteArray → ByteArray

/-- The prover that signs with zero bytes, and proves and merges into no bytes.

It is for code that checks no leanXMSS signature. -/
def XMSSProver.zero : XMSSProver where
  sign _ _ _ := default
  proveAggregates _ _ := .empty
  mergeProofs _ := .empty

end EthLib.Cryptography.Xmss
