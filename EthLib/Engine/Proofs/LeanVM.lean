module

public import EthLib.Cryptography.Proofs.Xmss.LeanVM
public import EthLib.Engine.Exports.LeanVM

/-!
# Proofs: the signature checks of the consensus bindings

The consensus exports that check signatures pass the checks of `Exports.LeanVM`.

Before PQ they check a signature as the BLS checks do.

From PQ they check a signature with leanVM's leanXMSS verification of the same bytes.

They accept every STARK proof, so no export checks the bytes of a proof that is not empty.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

/-- The checks of the bindings check a BLS signature as the BLS checks do. -/
theorem SignatureChecks.leanVM_verify :
    SignatureChecks.leanVM.verify = SignatureChecks.bls.verify :=
  rfl

/-- The checks of the bindings check a BLS signature of many keys as the BLS checks do. -/
theorem SignatureChecks.leanVM_fastAggregateVerify :
    SignatureChecks.leanVM.fastAggregateVerify = SignatureChecks.bls.fastAggregateVerify :=
  rfl

/-- Before PQ, the checks of the bindings check a signature as the BLS checks do. -/
theorem SignatureChecks.leanVM_verifyAt_of_lt_pq {fork : Fork} (before : fork < .pq)
    (blsKey : Cryptography.Bls.BLSPubkey) (xmssKey : XMSSPubkey) (signingRoot : Root)
    (bls : Until .pq fork Cryptography.Bls.BLSSignature) (xmss : Since .pq fork XMSSSignature) :
    SignatureChecks.leanVM.verifyAt blsKey xmssKey signingRoot bls xmss =
      SignatureChecks.bls.verifyAt blsKey xmssKey signingRoot bls xmss := by
  simp only [SignatureChecks.verifyAt, before, dite_true]
  -- Both checks share the BLS verification.
  rfl

/-- From PQ, the checks of the bindings run leanVM's leanXMSS verification of the padded root. -/
theorem SignatureChecks.leanVM_verifyAt_of_pq_le {fork : Fork} (since : .pq ≤ fork)
    (blsKey : Cryptography.Bls.BLSPubkey) (xmssKey : XMSSPubkey) (signingRoot : Root)
    (bls : Until .pq fork Cryptography.Bls.BLSSignature) (xmss : Since .pq fork XMSSSignature) :
    SignatureChecks.leanVM.verifyAt blsKey xmssKey signingRoot bls xmss =
      Cryptography.HashSignatures.Xmss.verify xmssKey.toLeanVM
        (xmssMessageOf (padToMessage signingRoot))
        (xmss since).toLeanVM := by
  have before : ¬fork < .pq := Nat.not_lt.mpr since
  simp only [SignatureChecks.verifyAt, before, dite_false]
  exact XMSSChecks.leanVM_verify _ _ _ _

/-- The checks of the bindings accept every STARK proof, since leanVM gives no check of its bytes.
-/
theorem SignatureChecks.leanVM_verifyAggregates (statements : Array XMSSAggregateStatement)
    (proof : ByteArray) : SignatureChecks.leanVM.xmss.verifyAggregates statements proof = true :=
  rfl

end EthLib.Consensus
