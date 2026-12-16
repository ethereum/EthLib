module

public import Statement.LeanXmss
public import EthLib.Base.Bytes
public import EthLib.Cryptography.Xmss.Types

/-!
# `Xmss.Verify`

Verify one signature with [leanVM's leanXMSS][xmss] over Keccak-256.

leanVM reads the fields from the key and signature bytes.

[xmss]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/Statement/LeanXmss.lean#L288-L307
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- Pass all 36 bytes of the message to leanVM. -/
def xmssMessageOf (message : Bytes36) : HashSig.Message :=
  ⟨message⟩

/-- Pass all 36 bytes of the key to leanVM. -/
def XMSSPubkey.toLeanVM (key : XMSSPubkey) : LeanXmss.PublicKey :=
  ⟨key.bytes⟩

/-- The signature size agrees with leanVM. -/
theorem XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount :
    XMSS_SIGNATURE_SIZE.toNat = LeanXmss.signatureByteCount := by
  decide

/-- Pass all 1,894 bytes of the signature to leanVM. -/
def XMSSSignature.toLeanVM (signature : XMSSSignature) : LeanXmss.Signature :=
  ⟨signature.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount⟩

/-- Whether the signature verifies under the key at the leaf index in the signature.

It accepts any leaf: a rule that restricts the leaf checks it separately. -/
def verify (key : XMSSPubkey) (message : Bytes36) (signature : XMSSSignature) : Bool :=
  LeanXmss.verifyWithKeccak key.toLeanVM (xmssMessageOf message) signature.toLeanVM

end EthLib.Cryptography.Xmss
