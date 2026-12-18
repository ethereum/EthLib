module

public import EthLib.Cryptography.Xmss.Verify

/-!
# `Xmss.Checks`

The checks select leanXMSS verification or a constant answer for each signature.

The caller supplies the check of STARK proofs and the prover.

A STARK proof shows the signatures of many keys at once, in place of an aggregate.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- The 40 bytes that leanXMSS signs for a 32-byte root: the root, then eight zero bytes.

From PQ a signing root is 32 bytes, so the root is padded. -/
def padToMessage (root : Bytes32) : Bytes40 :=
  root ++ (Vector.replicate 8 0 : Vector UInt8 8)

/-- Keys that signed one message, as a STARK proof states them. -/
structure XMSSAggregateStatement where
  /-- The keys, in order. -/
  pubkeys : Array XMSSPubkey
  /-- The message that each key signed. -/
  message : Bytes40
  deriving DecidableEq, Repr

/-- How to check one signature. -/
inductive XMSSSignatureCheck where
  /-- Check leanVM's leanXMSS scheme with EthLib's Keccak-256. -/
  | leanVM
  /-- Reject leanXMSS signatures when only BLS is enabled. -/
  | rejectAll
  /-- Skip the check for test vectors with placeholder signatures. -/
  | acceptAll

/-- The checks of leanXMSS signatures and of their STARK proofs. -/
structure XMSSChecks where
  /-- The rule for individual signatures. -/
  signatures : XMSSSignatureCheck
  /-- Whether the bytes of a proof prove a signature for each statement and each of its keys.

  Each such signature should be one of the message of its statement.

  A STARK proves a set of claims of keys on messages, so the order and repeats may not matter.

  This check is independent of the rule for individual signatures. -/
  verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool

/-- Check one signature according to the selected rule. -/
def XMSSChecks.verify (checks : XMSSChecks) (key : XMSSPubkey) (message : Bytes40)
    (signature : XMSSSignature) : Bool :=
  match checks.signatures with
  | .leanVM => Xmss.verify key message signature
  | .rejectAll => false
  | .acceptAll => true

/-- Check each signature against leanVM's scheme and use the given check for aggregate proofs. -/
def XMSSChecks.leanVM (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool) :
    XMSSChecks where
  signatures := .leanVM
  verifyAggregates := verifyAggregates

/-- Checks that reject every signature and every proof.

They suit code that carries no leanXMSS signature. -/
def XMSSChecks.rejectAll : XMSSChecks where
  signatures := .rejectAll
  verifyAggregates _ _ := false

/-- Checks that accept every signature and every proof.

Test vectors use them for the cases that carry placeholder signatures and proofs. -/
def XMSSChecks.acceptAll : XMSSChecks where
  signatures := .acceptAll
  verifyAggregates _ _ := true

/-- The leanXMSS steps of an honest node: it signs, proves signatures and merges STARK proofs.

The caller supplies these operations. -/
structure XMSSProver where
  /-- The signature of a message by a secret key, at a leaf of its tree. -/
  sign : Bytes32 → UInt64 → Bytes40 → XMSSSignature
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
