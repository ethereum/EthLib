module

public import EthLib.Cryptography.Proofs.HashSignatures
public import EthLib.Execution.Exports.LeanSphincs
import all EthLib.Base.Exports.Result

/-!
# The leanSPHINCS verifier with leanVM's verification

The specification takes the check of leanSPHINCS from the block environment.

The bindings pass leanVM's checks, which `Exports.LeanSphincs` defines.

Here that check is leanVM's verification of the same bytes, and nothing else.

A claim of the leanSPHINCS verifier then holds exactly when leanVM's verification accepts.

The state transition export, the run export of a transaction and the verification export pass them.

So does the JSON-RPC export.

The Engine API exports keep the default: they take no payload from Hegotá.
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

/-- The verification export of the bindings gives leanVM's verification of the same bytes. -/
theorem leanSphincsVerifyExport_eq (key message : Bytes32) (signature : Sphincs.Signature) :
    Exports.leanSphincsVerifyExport ⟨key.toArray⟩ ⟨message.toArray⟩ ⟨signature.bytes.toArray⟩ =
      .ok (if Sphincs.verify ⟨key⟩ ⟨message⟩ signature then 1 else 0) := by
  have hlen : (⟨signature.bytes.toArray⟩ : ByteArray).size = LEANSPHINCS_SIGNATURE_LENGTH := by
    rw [LEANSPHINCS_SIGNATURE_LENGTH_eq_signatureByteCount]
    exact signature.bytes.size_toArray
  have hkey : (⟨key.toArray⟩ : ByteArray).size = 32 := key.size_toArray
  have hmsg : (⟨message.toArray⟩ : ByteArray).size = 32 := message.size_toArray
  simp only [Exports.leanSphincsVerifyExport, hkey, hmsg, hlen, dite_true, ite_true]
  rw [← leanSphincsVerifier_leanVM]
  rfl

/-- An input of a wrong length is rejected with code 0.

The key and the message take 32 bytes, and the signature as many as a signature of leanVM. -/
theorem leanSphincsVerifyExport_error_of_size (publicKey message signature : ByteArray)
    (h : ¬(publicKey.size = 32 ∧ message.size = 32 ∧
      signature.size = LEANSPHINCS_SIGNATURE_LENGTH)) :
    ∃ reason, Exports.leanSphincsVerifyExport publicKey message signature = .error (0, reason) := by
  unfold Exports.leanSphincsVerifyExport
  by_cases hk : publicKey.size = 32
  · by_cases hm : message.size = 32
    · have hs : ¬signature.size = LEANSPHINCS_SIGNATURE_LENGTH := fun hs => h ⟨hk, hm, hs⟩
      simp only [hk, hm, hs, dite_true, ite_false]
      exact ⟨_, by simp [EthLib.Exports.rejectArgument, EthLib.Exports.toResult,
        Except.mapError]; exact ⟨rfl, rfl⟩⟩
    · simp only [hk, hm, dite_true, dite_false]
      exact ⟨_, by simp [EthLib.Exports.rejectArgument, EthLib.Exports.toResult,
        Except.mapError]; exact ⟨rfl, rfl⟩⟩
  · simp only [hk, dite_false]
    exact ⟨_, by simp [EthLib.Exports.rejectArgument, EthLib.Exports.toResult,
        Except.mapError]; exact ⟨rfl, rfl⟩⟩

/-- The state transition export passes leanVM's checks to the transition of the exports. -/
theorem stateTransitionExport_eq :
    Blocks.Exports.stateTransitionExport =
      EthLib.Exports.pyExport (Blocks.Exports.stateTransitionOf .leanVM) :=
  rfl

/-- The run export of a transaction passes leanVM's checks to the run of the exports. -/
theorem runExport_eq :
    Transactions.Exports.runExport =
      EthLib.Exports.pyExport (Transactions.Exports.runOf .leanVM) :=
  rfl

/-- The JSON-RPC export passes leanVM's checks to the chain view that it builds. -/
theorem serveExport_eq :
    Rpc.Exports.serveExport = EthLib.Exports.pyExport (Rpc.Exports.serveOf .leanVM) :=
  rfl

end EthLib.Execution.Evm
