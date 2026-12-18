module

public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Cryptography.Proofs.Xmss.ClaimSet
public import EthLib.Cryptography.Proofs.Xmss.LeanVM
public import EthLib.Engine.Exports.LeanVM

/-!
# Proofs: the signature checks of the consensus bindings

The consensus exports that check signatures pass the checks of `Exports.LeanVM`.

Before PQ they check a signature as the BLS checks do.

From PQ they check a signature with leanVM's leanXMSS verification of the same bytes.

The aggregate check passes the proof and every key and message to the supplied verifier.

Each pair omits the leaf index, so nothing here constrains the signing leaf.

These theorems hold for every verifier, including one that accepts every proof.

The PQ vectors use a separate check.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss
open EthLib.Exports (PyValue toPy)

variable (verifyProof : PyValue → Bool)

/-- The checks of the bindings check a BLS signature as the BLS checks do. -/
theorem SignatureChecks.leanVM_verify :
    (SignatureChecks.leanVM verifyProof).verify = SignatureChecks.bls.verify :=
  rfl

/-- The checks of the bindings check a BLS signature of many keys as the BLS checks do. -/
theorem SignatureChecks.leanVM_fastAggregateVerify :
    (SignatureChecks.leanVM verifyProof).fastAggregateVerify =
      SignatureChecks.bls.fastAggregateVerify :=
  rfl

/-- Before PQ, the checks of the bindings check a signature as the BLS checks do. -/
theorem SignatureChecks.leanVM_verifyAt_of_lt_pq {fork : Fork} (before : fork < .pq)
    (blsKey : Cryptography.Bls.BLSPubkey) (xmssKey : XMSSPubkey) (signingRoot : Root)
    (bls : Until .pq fork Cryptography.Bls.BLSSignature) (xmss : Since .pq fork XMSSSignature) :
    (SignatureChecks.leanVM verifyProof).verifyAt blsKey xmssKey signingRoot bls xmss =
      SignatureChecks.bls.verifyAt blsKey xmssKey signingRoot bls xmss := by
  simp only [SignatureChecks.verifyAt, before, dite_true]
  -- Both checks share the BLS verification.
  rfl

/-- From PQ, the checks of the bindings run leanVM's leanXMSS verification of the padded root. -/
theorem SignatureChecks.leanVM_verifyAt_of_pq_le {fork : Fork} (since : .pq ≤ fork)
    (blsKey : Cryptography.Bls.BLSPubkey) (xmssKey : XMSSPubkey) (signingRoot : Root)
    (bls : Until .pq fork Cryptography.Bls.BLSSignature) (xmss : Since .pq fork XMSSSignature) :
    (SignatureChecks.leanVM verifyProof).verifyAt blsKey xmssKey signingRoot bls xmss =
      Cryptography.HashSignatures.Xmss.verify xmssKey.toLeanVM
        (xmssMessageOf (padToMessage signingRoot))
        (xmss since).toLeanVM :=
  SignatureChecks.verifyAt_of_leanVM (checks := .leanVM verifyProof) rfl since blsKey xmssKey
    signingRoot bls xmss

/-- The verifier receives the proof and exactly the claims of the claim-set model. -/
theorem SignatureChecks.leanVM_verifyAggregates (statements : Array XMSSAggregateStatement)
    (proof : ByteArray) :
    (SignatureChecks.leanVM verifyProof).xmss.verifyAggregates statements proof =
      verifyProof (toPy (proof, (XMSSAggregateStatement.claims statements).map
        fun claim => (claim.1.bytes, claim.2))) := by
  simp only [SignatureChecks.leanVM, XMSSChecks.leanVM, aggregateProofArgs,
    XMSSAggregateStatement.claims, List.map_flatMap, List.map_map, Function.comp_def]

end EthLib.Consensus
