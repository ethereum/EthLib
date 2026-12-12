module

public import EthLib.Execution.Exports.LeanSphincs
import all EthLib.Base.Exports.Result

/-!
# The leanSPHINCS verifier under the checks of the exports

The specification takes the check of leanSPHINCS from the block environment.

The bindings pass the checks that `Exports.LeanSphincs` defines.

The execution bindings supply the EIP-8141 reference verifier.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.FrameTransactions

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

/-- The protocol verifier checks gas, length and key binding before calling the pinned scheme. -/
theorem proveWithProtocolVerifier_leanSphincs_reference (key message : Bytes32)
    (proof : ByteArray) (gas : Nat) :
    proveWithProtocolVerifier Exports.leanSphincsChecks LEANSPHINCS_VERIFIER
      key message proof gas = true ↔
    LEANSPHINCS_VERIFIER_GAS ≤ gas ∧ proof.size = LEANSPHINCS_PROOF_LENGTH ∧
    key = Cryptography.Hash.Keccak.keccak256 (proof.extract 0 LEANSPHINCS_PUBLIC_KEY_LENGTH) ∧
    Exports.verifyLeanSphincs (proof.extract 0 LEANSPHINCS_PUBLIC_KEY_LENGTH)
      (leanSphincsMessage message) (proof.extract LEANSPHINCS_PUBLIC_KEY_LENGTH proof.size) = true := by
  have h1 : LEANSPHINCS_VERIFIER ≠ SECP256K1_VERIFIER := by decide
  have h2 : LEANSPHINCS_VERIFIER ≠ P256_VERIFIER := by decide
  simp [proveWithProtocolVerifier, protocolVerifierGas, h1, h2, leanSphincsVerifier,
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

/-- The state transition export uses the reference leanSPHINCS check. -/
theorem stateTransitionExport_eq :
    Blocks.Exports.stateTransitionExport =
      EthLib.Exports.pyExport (Blocks.Exports.stateTransitionOf Exports.leanSphincsChecks) :=
  rfl

/-- The transaction run export uses the reference leanSPHINCS check. -/
theorem runExport_eq :
    Transactions.Exports.runExport =
      EthLib.Exports.pyExport (Transactions.Exports.runOf Exports.leanSphincsChecks) :=
  rfl

/-- The JSON-RPC export uses the reference leanSPHINCS check. -/
theorem serveExport_eq :
    Rpc.Exports.serveExport = EthLib.Exports.pyExport (Rpc.Exports.serveOf Exports.leanSphincsChecks) :=
  rfl

end EthLib.Execution.Evm
