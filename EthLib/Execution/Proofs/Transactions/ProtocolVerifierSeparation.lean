module

public import EthLib.Execution.Proofs.Evm.Secp256k1Verifier
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Base.Proofs.Address
import EthLib.Base.Proofs.U256

/-!
# Proofs: scheme separation of the EIP-8141 protocol verifiers

The two protocol verifiers accept proofs of two distinct lengths, so a proof fixes its verifier.

The secp256k1 verifier takes only left-padded addresses as keys.

So a proved claim whose key is `2^160` or more is a claim of the leanSPHINCS verifier.

Sources: [EIP-8141 at 2a8d5a46][eip-8141-2a8d5a46] for the two verifiers.

The lengths of their proofs follow [EIP-8141 at 4ac9c0fd][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#protocol-verifiers
[eip-8141-2a8d5a46]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base EthLib.Execution.FrameTransactions

/-- A proved claim fixes the length of its proof: 65 or 7740 bytes, by verifier. -/
theorem proveWithProtocolVerifier_size {verifiers : ProofVerifiers} {address : Address}
    {key msg : Bytes32} {proof : ByteArray} {gas : Nat}
    (h : proveWithProtocolVerifier verifiers address key msg proof gas = true) :
    (address = SECP256K1_VERIFIER ∧ proof.size = 65) ∨
      (address = LEANSPHINCS_VERIFIER ∧ proof.size = LEANSPHINCS_SIGNATURE_LENGTH) := by
  rcases proveWithProtocolVerifier_eq_true_iff.mp h with ⟨ha, -, hv⟩ | ⟨ha, -, hv⟩
  · exact .inl ⟨ha, (secp256k1Verifier_size_key hv).1⟩
  · exact .inr ⟨ha, (leanSphincsVerifier_eq_true_iff.mp hv).1⟩

/-- Two proved claims with the same proof bytes name the same verifier address.

The keys, messages, gas and block checks of the two claims may all differ. -/
theorem eq_of_proveWithProtocolVerifier {verifiers others : ProofVerifiers}
    {address other : Address} {key otherKey msg otherMsg : Bytes32} {proof : ByteArray}
    {gas otherGas : Nat}
    (h : proveWithProtocolVerifier verifiers address key msg proof gas = true)
    (h' : proveWithProtocolVerifier others other otherKey otherMsg proof otherGas = true) :
    address = other := by
  have hlen : LEANSPHINCS_SIGNATURE_LENGTH = 7740 := rfl
  -- The two lengths differ, so both claims are of the same case.
  rcases proveWithProtocolVerifier_size h with ⟨ha, hs⟩ | ⟨ha, hs⟩ <;>
    rcases proveWithProtocolVerifier_size h' with ⟨ho, hs'⟩ | ⟨ho, hs'⟩ <;>
    first
      | (exfalso; omega)
      | rw [ha, ho]

/-- A proved claim whose key is `2^160` or more is a claim of the leanSPHINCS verifier. -/
theorem eq_leanSphincs_of_proveWithProtocolVerifier {verifiers : ProofVerifiers}
    {address : Address} {key msg : Bytes32} {proof : ByteArray} {gas : Nat}
    (h : proveWithProtocolVerifier verifiers address key msg proof gas = true)
    (large : 2 ^ 160 ≤ (U256.fromBeBytes key).toNat) :
    address = LEANSPHINCS_VERIFIER := by
  -- The key of the secp256k1 verifier is a left-padded address, below `2^160`.
  have small : ∀ owner : Address, key = U256.toBeBytes owner.toU256 → False := by
    intro owner hk
    rw [hk, U256.fromBeBytes_toBeBytes] at large
    exact Nat.not_le.mpr (Address.toNat_toU256_lt owner) large
  rcases proveWithProtocolVerifier_eq_true_iff.mp h with ⟨-, -, hv⟩ | ⟨ha, -⟩
  · obtain ⟨-, owner, hk⟩ := secp256k1Verifier_size_key hv
    exact (small owner hk).elim
  · exact ha

end EthLib.Execution.Evm
