module

public import Spec.Schemes.LeanXmss
public import EthLib.Base.Bytes
public import EthLib.Cryptography.Xmss.Types

/-!
# `Xmss.Verify`

Verify one signature with [leanVM's leanXMSS][xmss] over Keccak-256.

leanVM reads the fields from the key and signature bytes.

[xmss]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- Pass all 40 bytes of the message to leanVM. -/
def xmssMessageOf (message : Bytes40) : HashSig.Message :=
  ⟨message⟩

/-- Pass all 40 bytes of the key to leanVM. -/
def XMSSPubkey.toLeanVM (key : XMSSPubkey) : LeanXmss.PublicKey :=
  ⟨key.bytes⟩

/-- The signature size agrees with leanVM. -/
theorem XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount :
    XMSS_SIGNATURE_SIZE.toNat = LeanXmss.signatureByteCount := by
  decide

/-- Pass all 2,264 bytes of the signature to leanVM. -/
def XMSSSignature.toLeanVM (signature : XMSSSignature) : LeanXmss.Signature :=
  ⟨signature.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount⟩

/-- Whether the signature verifies under the key at the leaf index in the signature.

It accepts any leaf: a rule that restricts the leaf checks it separately. -/
def verify (key : XMSSPubkey) (message : Bytes40) (signature : XMSSSignature) : Bool :=
  LeanXmss.verify key.toLeanVM (xmssMessageOf message) signature.toLeanVM

end EthLib.Cryptography.Xmss
