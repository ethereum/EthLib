module

public import EthLib.Execution.Proofs.Evm.P256Verifier
public import EthLib.Execution.Proofs.Evm.Secp256k1Verifier
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Base.Proofs.Address
import EthLib.Base.Proofs.U256

/-!
# Proofs: scheme separation of the EIP-8141 protocol verifiers

The three protocol verifiers accept proofs of three distinct lengths, so a proof fixes its verifier.

The two ECDSA verifiers take only left-padded addresses as keys.

So a proved claim whose key is `2^160` or more is a claim of the leanSPHINCS verifier.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base EthLib.Execution.FrameTransactions

/-- A proved claim fixes the length of its proof: 65, 128 or 7740 bytes, by verifier. -/
theorem proveWithProtocolVerifier_size {verifiers : ProofVerifiers} {address : Address}
    {key msg : Bytes32} {proof : ByteArray} {gas : Nat}
    (h : proveWithProtocolVerifier verifiers address key msg proof gas = true) :
    (address = SECP256K1_VERIFIER ∧ proof.size = 65) ∨
      (address = P256_VERIFIER ∧ proof.size = 128) ∨
      (address = LEANSPHINCS_VERIFIER ∧ proof.size = LEANSPHINCS_SIGNATURE_LENGTH) := by
  rcases proveWithProtocolVerifier_eq_true_iff.mp h with ⟨ha, -, hv⟩ | ⟨ha, -, hv⟩ | ⟨ha, -, hv⟩
  · exact .inl ⟨ha, (secp256k1Verifier_size_key hv).1⟩
  · exact .inr (.inl ⟨ha, (p256Verifier_size_key hv).1⟩)
  · exact .inr (.inr ⟨ha, (leanSphincsVerifier_eq_true_iff.mp hv).1⟩)

/-- Two proved claims with the same proof bytes name the same verifier address.

The keys, messages, gas and block checks of the two claims may all differ. -/
theorem eq_of_proveWithProtocolVerifier {verifiers others : ProofVerifiers}
    {address other : Address} {key otherKey msg otherMsg : Bytes32} {proof : ByteArray}
    {gas otherGas : Nat}
    (h : proveWithProtocolVerifier verifiers address key msg proof gas = true)
    (h' : proveWithProtocolVerifier others other otherKey otherMsg proof otherGas = true) :
    address = other := by
  have hlen : LEANSPHINCS_SIGNATURE_LENGTH = 7740 := rfl
  -- The three lengths differ, so the two cases agree.
  rcases proveWithProtocolVerifier_size h with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ <;>
    rcases proveWithProtocolVerifier_size h' with ⟨ho, hs'⟩ | ⟨ho, hs'⟩ | ⟨ho, hs'⟩ <;>
    first
      | (exfalso; omega)
      | rw [ha, ho]

/-- A proved claim whose key is `2^160` or more is a claim of the leanSPHINCS verifier. -/
theorem eq_leanSphincs_of_proveWithProtocolVerifier {verifiers : ProofVerifiers}
    {address : Address} {key msg : Bytes32} {proof : ByteArray} {gas : Nat}
    (h : proveWithProtocolVerifier verifiers address key msg proof gas = true)
    (large : 2 ^ 160 ≤ (U256.fromBeBytes key).toNat) :
    address = LEANSPHINCS_VERIFIER := by
  -- The key of an ECDSA verifier is a left-padded address, below `2^160`.
  have small : ∀ owner : Address, key = U256.toBeBytes owner.toU256 → False := by
    intro owner hk
    rw [hk, U256.fromBeBytes_toBeBytes] at large
    exact Nat.not_le.mpr (Address.toNat_toU256_lt owner) large
  rcases proveWithProtocolVerifier_eq_true_iff.mp h with ⟨-, -, hv⟩ | ⟨-, -, hv⟩ | ⟨ha, -⟩
  · obtain ⟨-, owner, hk⟩ := secp256k1Verifier_size_key hv
    exact (small owner hk).elim
  · obtain ⟨-, owner, hk⟩ := p256Verifier_size_key hv
    exact (small owner hk).elim
  · exact ha

end EthLib.Execution.Evm
