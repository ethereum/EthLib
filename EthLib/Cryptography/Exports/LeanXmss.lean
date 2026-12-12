module

public import Statement.LeanXmss
public import EthLib.Cryptography.Xmss.Checks

/-!
# `Exports.LeanXmss`

leanVM's leanXMSS verification as the checks of leanXMSS signatures, for the consensus exports.

leanVM defines leanXMSS and its verification, in [`formal/Statement/LeanXmss.lean`][xmss].

There `LeanXmss.verifyWithKeccak` is the verification over Keccak-256.

A key, a message and a signature here hold the same bytes as leanVM's values.

leanVM gives no check of the bytes of a STARK proof, so the check of proofs stays an argument.

This module imports leanVM, so it sits in the library of the exports that import leanVM.

[xmss]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/Statement/LeanXmss.lean#L306-L308
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- A message as leanVM's message: the same 36 bytes. -/
def xmssMessageOf (message : Bytes36) : HashSig.Message :=
  ⟨message⟩

/-- A key as leanVM's key: the same 36 bytes. -/
def XMSSPubkey.toLeanVM (key : XMSSPubkey) : LeanXmss.PublicKey :=
  ⟨key.bytes⟩

/-- A signature here has as many bytes as a signature of leanVM. -/
theorem XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount :
    XMSS_SIGNATURE_SIZE.toNat = LeanXmss.signatureByteCount := by
  decide

/-- A signature as leanVM's signature: the same 1894 bytes. -/
def XMSSSignature.toLeanVM (signature : XMSSSignature) : LeanXmss.Signature :=
  ⟨signature.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount⟩

/-- The checks with leanVM's leanXMSS verification of signatures, and a given check of proofs. -/
def XMSSChecks.leanVM (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool) :
    XMSSChecks where
  verify key message signature :=
    LeanXmss.verifyWithKeccak key.toLeanVM (xmssMessageOf message) signature.toLeanVM
  verifyAggregates := verifyAggregates

end EthLib.Cryptography.Xmss
