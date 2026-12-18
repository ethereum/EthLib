module

public import EthLib.Execution.Proofs.Evm.Secp256k1Verifier
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: scheme separation of the EIP-8141 protocol verifiers

The two protocol verifiers accept inputs of two distinct lengths, so an input fixes its verifier.

The secp256k1 verifier takes 131 bytes that start with `[32, 32]`.

The leanSPHINCS verifier takes 6854 bytes that start with `[40, 40]`.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4cebdca7c381465dfe83f761be46786e8c63489c/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base EthLib.Execution.FrameTransactions

/-- An accepted input fixes its length and both length bytes, by verifier:

- 131 bytes that start with `[32, 32]` for the secp256k1 verifier;
- 6854 bytes that start with `[40, 40]` for the leanSPHINCS verifier. -/
theorem proveProtocolInput_size {verifiers : ProofVerifiers} {address : Address}
    {input : ByteArray} {gas : Nat}
    (h : proveProtocolInput verifiers address input gas = true) :
    (address = SECP256K1_VERIFIER ∧ input.size = 131 ∧
        input[0]? = some 32 ∧ input[1]? = some 32) ∨
      (address = LEANSPHINCS_VERIFIER ∧ input.size = LEANSPHINCS_INPUT_LENGTH ∧
        input[0]? = some 40 ∧ input[1]? = some 40) := by
  rcases proveProtocolInput_eq_true_iff.mp h with
    ⟨ha, -, key, msg, proof, hparts, hv⟩ | ⟨ha, -, hv⟩
  · -- The split leaves a proof of 65 bytes after the first 66.
    have hproof := (secp256k1Verifier_size_key hv).1
    unfold secp256k1InputParts at hparts
    split at hparts
    · cases hparts
    rename_i hlong
    simp only [not_or, Decidable.not_not, Nat.not_lt] at hlong
    simp only [Option.some.injEq, Prod.mk.injEq] at hparts
    obtain ⟨-, -, rfl⟩ := hparts
    rw [ByteArray.size_extract, Nat.min_self] at hproof
    exact .inl ⟨ha, by omega, hlong.2.1, hlong.2.2⟩
  · obtain ⟨hsize, h0, h1, -⟩ := leanSphincsVerifier_eq_true_iff.mp hv
    exact .inr ⟨ha, hsize, h0, h1⟩

/-- Two verifiers that accept the same input are the same address.

The gas and the block checks of the two may differ. -/
theorem eq_of_proveProtocolInput {verifiers others : ProofVerifiers} {address other : Address}
    {input : ByteArray} {gas otherGas : Nat}
    (h : proveProtocolInput verifiers address input gas = true)
    (h' : proveProtocolInput others other input otherGas = true) :
    address = other := by
  rcases proveProtocolInput_size h with ⟨ha, hs, -⟩ | ⟨ha, hs, -⟩ <;>
    rcases proveProtocolInput_size h' with ⟨ho, hs', -⟩ | ⟨ho, hs', -⟩ <;>
    simp_all [LEANSPHINCS_INPUT_LENGTH, LEANSPHINCS_PUBLIC_KEY_LENGTH,
      LEANSPHINCS_MESSAGE_LENGTH, LEANSPHINCS_SIGNATURE_LENGTH]

end EthLib.Execution.Evm
