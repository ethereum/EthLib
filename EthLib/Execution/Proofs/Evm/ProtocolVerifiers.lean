module

public import EthLib.Execution.Exports.LeanSphincs
public import EthLib.Cryptography.Proofs.Hash.Keccak.LeanSphincs
import all EthLib.Base.Exports.Result
import EthLib.Cryptography.Proofs.LeanSphincs

/-!
# The leanSPHINCS verifier under the checks of the exports

The specification takes the check of leanSPHINCS from the block environment.

The exports of blocks, of one transaction and of JSON-RPC pass the leanSPHINCS check of EIP-8141.

In a lawful monad, deterministic Keccak-f[1600] forward answers give the export's verdict.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.FrameTransactions

/-- In a lawful monad, deterministic Keccak-f[1600] forward answers give the export's verdict.

So the export's answers to random draws and inverse queries do not change its verdict. -/
theorem simulateQ_verify_eq_verifyLeanSphincs {m : Type → Type} [Monad m] [LawfulMonad m]
    (other : QueryImpl leanSphincs.Model.RandomPermutationOracles m)
    (h : ∀ x, other (.inr (.forward x)) = pure (leanSphincs.Keccak.keccakF1600 x))
    (publicKey message signature : ByteArray) :
    simulateQ other (leanSphincs.Spec.verify publicKey.data.toList
      message.data.toList signature.data.toList) =
      pure (Exports.verifyLeanSphincs publicKey message signature) := by
  -- Swap in the export's oracle, its answers lifted to the monad by `pure`.
  rw [Cryptography.LeanSphincs.simulateQ_verify_eq_of_forward_eq
    (right := fun q => MonadHom.pure m (Exports.keccakForward q)) h]
  exact (simulateQ_natural (impl := Exports.keccakForward) (MonadHom.pure m) _).symm

/-- With the model's oracles answered by Keccak-f[1600], the scheme verifies as the export.

The random permutation model draws that permutation uniformly instead. -/
theorem simulateQ_permutationImpl_verify_eq_verifyLeanSphincs
    (publicKey message signature : ByteArray) :
    simulateQ (leanSphincs.Model.permutationImpl
        (Equiv.ofBijective leanSphincs.Keccak.keccakF1600
          Cryptography.Hash.Keccak.leanSphincs_keccakF1600_bijective))
      (leanSphincs.Spec.verify publicKey.data.toList message.data.toList signature.data.toList) =
      pure (Exports.verifyLeanSphincs publicKey message signature) :=
  simulateQ_verify_eq_verifyLeanSphincs _ (fun _ => rfl) _ _ _

/-- The public key of the verifier has the length of a key of the pinned scheme. -/
theorem LEANSPHINCS_PUBLIC_KEY_LENGTH_eq : LEANSPHINCS_PUBLIC_KEY_LENGTH = 2 * leanSphincs.Spec.N :=
  rfl

/-- The message of the verifier has the length that the pinned scheme signs. -/
theorem LEANSPHINCS_MESSAGE_LENGTH_eq : LEANSPHINCS_MESSAGE_LENGTH = leanSphincs.Spec.MSG_LEN :=
  rfl

/-- The signature of the verifier has the length of a signature of the pinned scheme. -/
theorem LEANSPHINCS_SIGNATURE_LENGTH_eq : LEANSPHINCS_SIGNATURE_LENGTH = leanSphincs.Spec.SIG := by
  decide

/-- The exported checks accept an input of the leanSPHINCS verifier exactly when:

- the gas covers the price of the verifier;
- the input is 6854 bytes, and both its length bytes are 40;
- the scheme accepts bytes 82 on as a signature of bytes 42 to 82 under bytes 2 to 42. -/
theorem proveProtocolInput_leanSphincsChecks_iff (input : ByteArray) (gas : Nat) :
    proveProtocolInput Exports.leanSphincsChecks LEANSPHINCS_VERIFIER input gas = true ↔
      -- The gas covers the price.
      LEANSPHINCS_VERIFIER_GAS ≤ gas ∧
      -- The input has its length, and a 40-byte key and a 40-byte message.
      input.size = LEANSPHINCS_INPUT_LENGTH ∧ input[0]? = some 40 ∧ input[1]? = some 40 ∧
      -- The scheme accepts the signature.
      Exports.verifyLeanSphincs (input.extract 2 42) (input.extract 42 82)
        (input.extract 82 input.size) = true := by
  have h1 : LEANSPHINCS_VERIFIER ≠ SECP256K1_VERIFIER := by decide
  simp [proveProtocolInput, protocolVerifierGas, h1, leanSphincsVerifier,
    Exports.leanSphincsChecks, and_assoc]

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
