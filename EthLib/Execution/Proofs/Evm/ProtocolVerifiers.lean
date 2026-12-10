module

public import EthLib.Execution.Exports.LeanSphincs
import all EthLib.Base.Exports.Result

/-!
# The leanSPHINCS verifier under the checks of the exports

The specification takes the check of leanSPHINCS from the block environment.

The bindings pass the checks that `Exports.LeanSphincs` defines.

leanVM's statement at the pinned commit defines the 144-bit leanSPHINCS, which EIP-8141 does not take.

So those checks prove no claim of the leanSPHINCS verifier.

The state transition export, the run export of a transaction and the verification export pass them.

So does the JSON-RPC export.

The Engine API exports keep the default: they take no payload from Hegotá.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Cryptography.HashSignatures
open EthLib.Execution.FrameTransactions

/-- The checks of the exports prove no claim of the leanSPHINCS verifier.

leanVM's statement at the pinned commit defines no leanSPHINCS of EIP-8141. -/
theorem proveWithProtocolVerifier_leanVM_leanSphincs (key message : Bytes32)
    (proof : ByteArray) (gas : Nat) :
    proveWithProtocolVerifier .leanVM LEANSPHINCS_VERIFIER key message proof gas = false := by
  have hgas : protocolVerifierGas LEANSPHINCS_VERIFIER = some LEANSPHINCS_VERIFIER_GAS := by
    decide
  have h1 : ¬LEANSPHINCS_VERIFIER = SECP256K1_VERIFIER := by decide
  have h2 : ¬LEANSPHINCS_VERIFIER = P256_VERIFIER := by decide
  simp only [proveWithProtocolVerifier, hgas, h1, h2, ite_false, leanSphincsVerifier,
    ProofVerifiers.leanVM, Bool.and_false]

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

/-- An input of a wrong length is rejected with code 0.

The key and the message take 32 bytes, and the signature 7740 bytes, by EIP-8141. -/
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
