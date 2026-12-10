module

public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: exact specification of the EIP-8141 secp256k1 protocol verifier

The verifier at `0x81a1` accepts a 65-byte claim iff it is a low-`s` ECDSA signature by `key`.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions

/-- The secp256k1 verifier accepts a 65-byte claim iff its scalars are low-`s` and recover `key`. -/
theorem secp256k1Verifier_eq_true_iff {key msg : Bytes32} {proof : ByteArray} {v r s : Nat}
    (hsize : proof.size = 65)
    (hv : (proof[0]'(by omega)).toNat = v)
    (hr : (claimWord proof 1).toNat = r)
    (hs : (claimWord proof 33).toNat = s) :
    secp256k1Verifier key msg proof = true ↔
      v ≤ 1 ∧ 0 < r ∧ r < Fn.modulus ∧ 0 < s ∧ s ≤ Fn.modulus / 2 ∧
      ∃ x y : Fp,
        Ecdsa.recover msg r s (if v = 0 then (0 : Fin 2) else 1) = .ok (.affine x y) ∧
        key = (address x y).toU256.toBeBytes := by
  constructor
  · intro hok
    have hne : ¬ proof.size ≠ 65 := by omega
    unfold secp256k1Verifier at hok
    rw [dite_eq_right hne] at hok
    dsimp only at hok
    rw [hv, hr, hs] at hok
    by_cases hg : v ≤ 1 ∧ 0 < r ∧ r < Fn.modulus ∧ 0 < s ∧ Ecdsa.isLowS s
    · rw [ite_eq_left hg] at hok
      obtain ⟨h1, h2, h3, h4, h5⟩ := hg
      have h5' : s ≤ Fn.modulus / 2 := by simpa [Ecdsa.isLowS] using h5
      refine ⟨h1, h2, h3, h4, h5', ?_⟩
      cases hrec : Ecdsa.recover msg r s (if v = 0 then (0 : Fin 2) else 1) with
      | ok p =>
        cases p with
        | infinity => simp [hrec] at hok
        | affine x y =>
          simp only [hrec] at hok
          exact ⟨x, y, rfl, of_decide_eq_true (by simpa using hok)⟩
      | error e => simp [hrec] at hok
    · rw [ite_eq_right hg] at hok
      simp at hok
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, x, y, hrec, hkey⟩ := h
    have hne : ¬ proof.size ≠ 65 := by omega
    unfold secp256k1Verifier
    rw [dite_eq_right hne]
    dsimp only
    rw [hv, hr, hs]
    rw [ite_eq_left]
    · rw [hrec]
      simpa using hkey
    · exact ⟨h1, h2, h3, h4, by simpa [Ecdsa.isLowS] using h5⟩

/-- An accepted claim carries a low `s`: the verifier never accepts a malleable signature. -/
theorem secp256k1Verifier_lowS {key msg : Bytes32} {proof : ByteArray} {v r s : Nat}
    (hsize : proof.size = 65)
    (hv : (proof[0]'(by omega)).toNat = v)
    (hr : (claimWord proof 1).toNat = r)
    (hs : (claimWord proof 33).toNat = s)
    (hok : secp256k1Verifier key msg proof = true) :
    s ≤ Fn.modulus / 2 := by
  have h := (secp256k1Verifier_eq_true_iff hsize hv hr hs).mp hok
  exact h.2.2.2.2.1

/-- No high-`s` claim is accepted by the secp256k1 verifier. -/
theorem secp256k1Verifier_rejects_highS {key msg : Bytes32} {proof : ByteArray} {v r s : Nat}
    (hsize : proof.size = 65)
    (hv : (proof[0]'(by omega)).toNat = v)
    (hr : (claimWord proof 1).toNat = r)
    (hs : (claimWord proof 33).toNat = s)
    (hhigh : Fn.modulus / 2 < s) :
    secp256k1Verifier key msg proof = false := by
  cases h : secp256k1Verifier key msg proof with
  | false => rfl
  | true =>
    have hlow := secp256k1Verifier_lowS hsize hv hr hs h
    omega

/-- The frame-level judgement at `0x81a1` matches the verifier spec when gas covers the price. -/
theorem proveWithProtocolVerifier_secp256k1_iff {verifiers : ProofVerifiers} {key msg : Bytes32}
    {proof : ByteArray} {v r s gas : Nat}
    (hsize : proof.size = 65)
    (hv : (proof[0]'(by omega)).toNat = v)
    (hr : (claimWord proof 1).toNat = r)
    (hs : (claimWord proof 33).toNat = s) :
    proveWithProtocolVerifier verifiers SECP256K1_VERIFIER key msg proof gas = true ↔
      SECP256K1_VERIFIER_GAS ≤ gas ∧
      v ≤ 1 ∧ 0 < r ∧ r < Fn.modulus ∧ 0 < s ∧ s ≤ Fn.modulus / 2 ∧
      ∃ x y : Fp,
        Ecdsa.recover msg r s (if v = 0 then (0 : Fin 2) else 1) = .ok (.affine x y) ∧
        key = (address x y).toU256.toBeBytes := by
  rw [proveWithProtocolVerifier_eq_true_iff]
  constructor
  · rintro (⟨_, hgas, hok⟩ | ⟨haddr, _⟩ | ⟨haddr, _⟩)
    · exact ⟨hgas, (secp256k1Verifier_eq_true_iff hsize hv hr hs).mp hok⟩
    · exact absurd haddr (by decide)
    · exact absurd haddr (by decide)
  · rintro ⟨hgas, hspec⟩
    exact Or.inl ⟨rfl, hgas, (secp256k1Verifier_eq_true_iff hsize hv hr hs).mpr hspec⟩

end EthLib.Execution.Transactions
