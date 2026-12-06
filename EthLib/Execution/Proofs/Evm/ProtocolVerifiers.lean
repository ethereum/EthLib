module

public import EthLib.Cryptography.Proofs.HashSignatures
public import EthLib.Execution.Evm.ProtocolVerifiers

/-!
# The leanSPHINCS verifier with leanVM's verification

The specification takes the check of leanSPHINCS from the block environment.

Here the check is leanVM's verification of the same bytes, and nothing else.

A claim of the leanSPHINCS verifier then holds exactly when leanVM's verification accepts.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Cryptography.HashSignatures
open EthLib.Execution.FrameTransactions

/-- The proof of the leanSPHINCS verifier has as many bytes as a signature of leanVM. -/
theorem LEANSPHINCS_SIGNATURE_LENGTH_eq_signatureByteCount :
    LEANSPHINCS_SIGNATURE_LENGTH = _root_.Sphincs.signatureByteCount := by
  decide

/-- The checks with leanVM's leanSPHINCS verification of the same bytes.

They reject a string of any other length than a signature. -/
def ProofVerifiers.leanVM : ProofVerifiers where
  leanSphincs key message signature :=
    if h : signature.data.size = _root_.Sphincs.signatureByteCount then
      Sphincs.verify ⟨key⟩ ⟨message⟩ ⟨⟨signature.data, h⟩⟩
    else false

/-- With leanVM's checks, the leanSPHINCS verifier is leanVM's verification of the same bytes. -/
theorem leanSphincsVerifier_leanVM (key message : Bytes32) (signature : Sphincs.Signature) :
    leanSphincsVerifier .leanVM key message ⟨signature.bytes.toArray⟩ =
      Sphincs.verify ⟨key⟩ ⟨message⟩ signature := by
  have hsize : signature.bytes.toArray.size = _root_.Sphincs.signatureByteCount :=
    signature.bytes.size_toArray
  have hlen : (⟨signature.bytes.toArray⟩ : ByteArray).size = LEANSPHINCS_SIGNATURE_LENGTH := by
    rw [LEANSPHINCS_SIGNATURE_LENGTH_eq_signatureByteCount]
    exact hsize
  -- Unfold the checks only: reducing the verification itself would evaluate the scheme.
  simp only [leanSphincsVerifier, ProofVerifiers.leanVM, hlen, hsize, decide_true,
    Bool.true_and, dite_true]

/-- With leanVM's checks, a claim of the leanSPHINCS verifier holds exactly when:

- the gas covers its price;
- the proof is a signature that leanVM's verification accepts. -/
theorem proveWithProtocolVerifier_leanVM_leanSphincs (key message : Bytes32)
    (proof : ByteArray) (gas : Nat) :
    proveWithProtocolVerifier .leanVM LEANSPHINCS_VERIFIER key message proof gas = true ↔
      LEANSPHINCS_VERIFIER_GAS ≤ gas ∧ ∃ signature : Sphincs.Signature,
        proof = ⟨signature.bytes.toArray⟩ ∧ Sphincs.verify ⟨key⟩ ⟨message⟩ signature = true := by
  have hgas : protocolVerifierGas LEANSPHINCS_VERIFIER = some LEANSPHINCS_VERIFIER_GAS := by
    decide
  have h1 : ¬LEANSPHINCS_VERIFIER = SECP256K1_VERIFIER := by decide
  have h2 : ¬LEANSPHINCS_VERIFIER = P256_VERIFIER := by decide
  simp only [proveWithProtocolVerifier, hgas, h1, h2, ite_false, Bool.and_eq_true,
    decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨hsize, hv⟩ := Bool.and_eq_true_iff.mp h
    have hsize : proof.data.size = _root_.Sphincs.signatureByteCount := by
      rw [← LEANSPHINCS_SIGNATURE_LENGTH_eq_signatureByteCount]
      exact of_decide_eq_true hsize
    refine ⟨⟨⟨proof.data, hsize⟩⟩, rfl, ?_⟩
    simpa only [ProofVerifiers.leanVM, hsize, dite_true] using hv
  · rintro ⟨signature, rfl, hv⟩
    rw [leanSphincsVerifier_leanVM]
    exact hv

/-- The checks that reject every proof prove no claim of the leanSPHINCS verifier. -/
theorem proveWithProtocolVerifier_rejectAll_leanSphincs (key message : Bytes32)
    (proof : ByteArray) (gas : Nat) :
    proveWithProtocolVerifier .rejectAll LEANSPHINCS_VERIFIER key message proof gas = false := by
  have hgas : protocolVerifierGas LEANSPHINCS_VERIFIER = some LEANSPHINCS_VERIFIER_GAS := by
    decide
  have h1 : ¬LEANSPHINCS_VERIFIER = SECP256K1_VERIFIER := by decide
  have h2 : ¬LEANSPHINCS_VERIFIER = P256_VERIFIER := by decide
  simp only [proveWithProtocolVerifier, hgas, h1, h2, ite_false, leanSphincsVerifier,
    ProofVerifiers.rejectAll, Bool.and_false]

end EthLib.Execution.Evm
