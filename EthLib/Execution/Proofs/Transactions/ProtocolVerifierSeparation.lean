module

public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Base.Proofs.Address
import EthLib.Base.Proofs.U256

/-!
# Proofs: scheme separation of the EIP-8141 protocol verifiers

The three protocol verifiers accept proofs of three distinct lengths, so a proof fixes its verifier.

The two ECDSA verifiers accept only left-padded addresses, so keys at least `2^160` go to `0x81a3`.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions

/-- The secp256k1 verifier accepts only a 65-byte proof for a left-padded address key. -/
theorem secp256k1Verifier_size_key {key msg : Bytes32} {proof : ByteArray}
    (h : secp256k1Verifier key msg proof = true) :
    proof.size = 65 ∧ ∃ owner : Address, key = U256.toBeBytes owner.toU256 := by
  unfold secp256k1Verifier at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i hsize
    refine ⟨Classical.not_not.mp hsize, ?_⟩
    dsimp only at h
    split at h
    · -- Case on the recovered point without a splitter of the match.
      generalize EthLib.Cryptography.Secp256k1.Ecdsa.recover msg _ _ _ = res at h
      rcases res with _ | point
      · exact absurd h Bool.false_ne_true
      · cases point with
        | affine x y => exact ⟨_, of_decide_eq_true h⟩
        | _ => exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

/-- The P-256 verifier accepts only a 128-byte proof for a left-padded address key. -/
theorem p256Verifier_size_key {key msg : Bytes32} {proof : ByteArray}
    (h : p256Verifier key msg proof = true) :
    proof.size = 128 ∧ ∃ owner : Address, key = U256.toBeBytes owner.toU256 := by
  unfold p256Verifier at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i hsize
    refine ⟨Classical.not_not.mp hsize, ?_⟩
    dsimp only at h
    split at h
    · rename_i hcheck
      exact ⟨_, hcheck.2.2.2.2⟩
    · exact absurd h Bool.false_ne_true

/-- The leanSPHINCS verifier accepts only a 7740-byte proof that the supplied checks accept. -/
theorem leanSphincsVerifier_size_check {verifiers : ProofVerifiers} {key msg : Bytes32}
    {proof : ByteArray} (h : leanSphincsVerifier verifiers key msg proof = true) :
    proof.size = LEANSPHINCS_SIGNATURE_LENGTH ∧ verifiers.leanSphincs key msg proof = true := by
  unfold leanSphincsVerifier at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, h.2⟩

/-- The word of a left-padded address is below `2^160`. -/
private theorem toNat_fromBeBytes_lt (owner : Address) :
    (U256.fromBeBytes (U256.toBeBytes owner.toU256)).toNat < 2 ^ 160 := by
  rw [U256.fromBeBytes_toBeBytes, Address.toNat_toU256]
  have h := ByteOrder.ofBE_lt owner.toList
  rw [Vector.length_toList] at h
  exact Nat.lt_of_lt_of_le h (by decide)

/-- The three EIP-8141 protocol verifiers are separated by proof length and key domain.

Each accepted proof fixes its verifier, and keys at least `2^160` go only to leanSPHINCS.

The ECDSA verifiers ignore block checks, gas is monotone, and all three activate at Hegota. -/
theorem proveWithProtocolVerifier_scheme_separation
    {verifiers : ProofVerifiers} {address : Address} {key msg : Bytes32} {proof : ByteArray}
    {gas : Nat}
    (accepted : proveWithProtocolVerifier verifiers address key msg proof gas = true) :
    ((address = SECP256K1_VERIFIER ∧ proof.size = 65 ∧ SECP256K1_VERIFIER_GAS ≤ gas ∧
        ∃ owner : Address, key = U256.toBeBytes owner.toU256) ∨
      (address = P256_VERIFIER ∧ proof.size = 128 ∧ P256_VERIFIER_GAS ≤ gas ∧
        ∃ owner : Address, key = U256.toBeBytes owner.toU256) ∨
      (address = LEANSPHINCS_VERIFIER ∧ proof.size = LEANSPHINCS_SIGNATURE_LENGTH ∧
        LEANSPHINCS_VERIFIER_GAS ≤ gas ∧ verifiers.leanSphincs key msg proof = true)) ∧
    (∀ (others : ProofVerifiers) (other : Address) (otherKey otherMsg : Bytes32)
        (otherGas : Nat),
      proveWithProtocolVerifier others other otherKey otherMsg proof otherGas = true →
        other = address) ∧
    (2 ^ 160 ≤ (U256.fromBeBytes key).toNat → address = LEANSPHINCS_VERIFIER) ∧
    (∀ others : ProofVerifiers, address ≠ LEANSPHINCS_VERIFIER →
      proveWithProtocolVerifier others address key msg proof gas = true) ∧
    (∀ more : Nat, gas ≤ more →
      proveWithProtocolVerifier verifiers address key msg proof more = true) ∧
    (∀ fork : Fork, isProtocolVerifier fork address = true ↔ .hegota ≤ fork) := by
  -- Each accepting verifier fixes the length of the proof.
  have sizes : ∀ {vs : ProofVerifiers} {a : Address} {k m : Bytes32} {g : Nat},
      proveWithProtocolVerifier vs a k m proof g = true →
        (a = SECP256K1_VERIFIER ∧ proof.size = 65) ∨
          (a = P256_VERIFIER ∧ proof.size = 128) ∨
          (a = LEANSPHINCS_VERIFIER ∧ proof.size = LEANSPHINCS_SIGNATURE_LENGTH) := by
    intro vs a k m g h
    rcases proveWithProtocolVerifier_eq_true_iff.mp h with
      ⟨ha, -, hv⟩ | ⟨ha, -, hv⟩ | ⟨ha, -, hv⟩
    · exact .inl ⟨ha, (secp256k1Verifier_size_key hv).1⟩
    · exact .inr (.inl ⟨ha, (p256Verifier_size_key hv).1⟩)
    · exact .inr (.inr ⟨ha, (leanSphincsVerifier_size_check hv).1⟩)
  have shape :
      (address = SECP256K1_VERIFIER ∧ proof.size = 65 ∧ SECP256K1_VERIFIER_GAS ≤ gas ∧
          ∃ owner : Address, key = U256.toBeBytes owner.toU256) ∨
        (address = P256_VERIFIER ∧ proof.size = 128 ∧ P256_VERIFIER_GAS ≤ gas ∧
          ∃ owner : Address, key = U256.toBeBytes owner.toU256) ∨
        (address = LEANSPHINCS_VERIFIER ∧ proof.size = LEANSPHINCS_SIGNATURE_LENGTH ∧
          LEANSPHINCS_VERIFIER_GAS ≤ gas ∧ verifiers.leanSphincs key msg proof = true) := by
    rcases proveWithProtocolVerifier_eq_true_iff.mp accepted with
      ⟨ha, hg, hv⟩ | ⟨ha, hg, hv⟩ | ⟨ha, hg, hv⟩
    · exact .inl ⟨ha, (secp256k1Verifier_size_key hv).1, hg, (secp256k1Verifier_size_key hv).2⟩
    · exact .inr (.inl ⟨ha, (p256Verifier_size_key hv).1, hg, (p256Verifier_size_key hv).2⟩)
    · exact .inr (.inr ⟨ha, (leanSphincsVerifier_size_check hv).1, hg,
        (leanSphincsVerifier_size_check hv).2⟩)
  have hlen : LEANSPHINCS_SIGNATURE_LENGTH = 7740 := rfl
  refine ⟨shape, ?_, ?_, ?_, ?_, ?_⟩
  · -- Two accepting verifiers see one length, so they are one verifier.
    intro others other otherKey otherMsg otherGas h
    rcases sizes h with ⟨ho, hs⟩ | ⟨ho, hs⟩ | ⟨ho, hs⟩ <;>
      rcases sizes accepted with ⟨ha, hs'⟩ | ⟨ha, hs'⟩ | ⟨ha, hs'⟩ <;>
      first
        | (exfalso; omega)
        | (rw [ho, ha])
  · -- The key of an ECDSA verifier is a left-padded address, below `2^160`.
    intro hbig
    rcases shape with ⟨-, -, -, owner, hk⟩ | ⟨-, -, -, owner, hk⟩ | ⟨ha, -⟩
    · rw [hk] at hbig
      exact absurd (toNat_fromBeBytes_lt owner) (Nat.not_lt.mpr hbig)
    · rw [hk] at hbig
      exact absurd (toNat_fromBeBytes_lt owner) (Nat.not_lt.mpr hbig)
    · exact ha
  · -- The ECDSA verifiers never read the checks that the block environment supplies.
    intro others hne
    rcases proveWithProtocolVerifier_eq_true_iff.mp accepted with
      ⟨ha, hg, hv⟩ | ⟨ha, hg, hv⟩ | ⟨ha, -, -⟩
    · exact proveWithProtocolVerifier_eq_true_iff.mpr (.inl ⟨ha, hg, hv⟩)
    · exact proveWithProtocolVerifier_eq_true_iff.mpr (.inr (.inl ⟨ha, hg, hv⟩))
    · exact absurd ha hne
  · -- More gas covers the price too.
    intro more hmore
    rcases proveWithProtocolVerifier_eq_true_iff.mp accepted with
      ⟨ha, hg, hv⟩ | ⟨ha, hg, hv⟩ | ⟨ha, hg, hv⟩
    · exact proveWithProtocolVerifier_eq_true_iff.mpr (.inl ⟨ha, Nat.le_trans hg hmore, hv⟩)
    · exact proveWithProtocolVerifier_eq_true_iff.mpr
        (.inr (.inl ⟨ha, Nat.le_trans hg hmore, hv⟩))
    · exact proveWithProtocolVerifier_eq_true_iff.mpr
        (.inr (.inr ⟨ha, Nat.le_trans hg hmore, hv⟩))
  · -- The address is one of the three, so the fork alone decides.
    intro fork
    have hmem : protocolVerifierAddresses.contains address = true := by
      rcases shape with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ <;>
        · rw [ha]
          decide
    simp only [isProtocolVerifier, hmem, Bool.and_true, ge_iff_le, decide_eq_true_eq]

end EthLib.Execution.Transactions
