module

public import EthLib.Execution.Exports.LeanSphincs
import all EthLib.Base.Exports.Result
import EthLib.Cryptography.Proofs.LeanSphincsForward

/-!
# The leanSPHINCS verifier under the checks of the exports

The specification takes the check of leanSPHINCS from the block environment.

The exports of blocks, of one transaction and of JSON-RPC pass the leanSPHINCS check of EIP-8141.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.FrameTransactions

/-- Any oracle that uses Keccak-f[1600] for forward queries gives the same Boolean verdict. -/
theorem verifyLeanSphincs_eq_of_forward_eq
    (other : QueryImpl leanSphincs.Model.RandomPermutationOracles Id)
    (h : ∀ x, other (.inr (.forward x)) = leanSphincs.Keccak.keccakF1600 x)
    (publicKey message signature : ByteArray) :
    Exports.verifyLeanSphincs publicKey message signature =
      Id.run (simulateQ other (leanSphincs.Spec.verify publicKey.data.toList
        message.data.toList signature.data.toList)) := by
  unfold Exports.verifyLeanSphincs
  exact congrArg Id.run (Cryptography.LeanSphincs.simulateQ_verify_eq_of_forward_eq
    (left := Exports.keccakForward) (right := other) (fun x => (h x).symm) _ _ _)

/-- The exported checks prove a leanSPHINCS claim exactly when:

- the gas covers the price of the verifier;
- the proof is a 36-byte public key and a 5646-byte signature;
- the key is the Keccak-256 hash of that public key;
- the scheme accepts the signature of the message and four zero bytes. -/
theorem proveWithProtocolVerifier_leanSphincsChecks_iff (key message : Bytes32)
    (proof : ByteArray) (gas : Nat) :
    proveWithProtocolVerifier Exports.leanSphincsChecks LEANSPHINCS_VERIFIER
      key message proof gas = true ↔
    LEANSPHINCS_VERIFIER_GAS ≤ gas ∧ proof.size = LEANSPHINCS_PROOF_LENGTH ∧
    key = Cryptography.Hash.Keccak.keccak256 (proof.extract 0 LEANSPHINCS_PUBLIC_KEY_LENGTH) ∧
    Exports.verifyLeanSphincs (proof.extract 0 LEANSPHINCS_PUBLIC_KEY_LENGTH)
      (leanSphincsMessage message)
      (proof.extract LEANSPHINCS_PUBLIC_KEY_LENGTH proof.size) = true := by
  have h1 : LEANSPHINCS_VERIFIER ≠ SECP256K1_VERIFIER := by decide
  simp [proveWithProtocolVerifier, protocolVerifierGas, h1, leanSphincsVerifier,
    Exports.leanSphincsChecks, and_assoc]
  intro _ _ _
  exact beq_iff_eq

/-- An input of the wrong length is rejected with code 0. -/
theorem leanSphincsVerifyExport_error_of_size (publicKey message signature : ByteArray)
    (h : ¬(publicKey.size = LEANSPHINCS_PUBLIC_KEY_LENGTH ∧
      message.size = LEANSPHINCS_MESSAGE_LENGTH ∧
      signature.size = LEANSPHINCS_SIGNATURE_LENGTH)) :
    ∃ reason, Exports.leanSphincsVerifyExport publicKey message signature = .error (0, reason) := by
  unfold Exports.leanSphincsVerifyExport
  by_cases hk : publicKey.size = LEANSPHINCS_PUBLIC_KEY_LENGTH
  · by_cases hm : message.size = LEANSPHINCS_MESSAGE_LENGTH
    · have hs : ¬signature.size = LEANSPHINCS_SIGNATURE_LENGTH := fun hs => h ⟨hk, hm, hs⟩
      simp only [hk, hm, hs, ite_true, ite_false]
      exact ⟨_, by simp [EthLib.Exports.rejectArgument, EthLib.Exports.toResult,
        Except.mapError]; exact ⟨rfl, rfl⟩⟩
    · simp only [hk, hm, ite_true, ite_false]
      exact ⟨_, by simp [EthLib.Exports.rejectArgument, EthLib.Exports.toResult,
        Except.mapError]; exact ⟨rfl, rfl⟩⟩
  · simp only [hk, ite_false]
    exact ⟨_, by simp [EthLib.Exports.rejectArgument, EthLib.Exports.toResult,
        Except.mapError]; exact ⟨rfl, rfl⟩⟩

/-- The state transition export uses the leanSPHINCS check of EIP-8141. -/
theorem stateTransitionExport_eq :
    Blocks.Exports.stateTransitionExport =
      EthLib.Exports.pyExport (Blocks.Exports.stateTransitionOf Exports.leanSphincsChecks) :=
  rfl

/-- The transaction run export uses the leanSPHINCS check of EIP-8141. -/
theorem runExport_eq :
    Transactions.Exports.runExport =
      EthLib.Exports.pyExport (Transactions.Exports.runOf Exports.leanSphincsChecks) :=
  rfl

/-- The JSON-RPC export uses the leanSPHINCS check of EIP-8141. -/
theorem serveExport_eq :
    Rpc.Exports.serveExport =
      EthLib.Exports.pyExport (Rpc.Exports.serveOf Exports.leanSphincsChecks) :=
  rfl

end EthLib.Execution.Evm
