module

public import EthLib.Cryptography.Proofs.Secp256k1.Recovery
public import EthLib.Cryptography.Proofs.Secp256k1.Sign
public import EthLib.Execution.Evm.ProtocolVerifiers
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: the secp256k1 protocol verifier of EIP-8141

It accepts a 65-byte proof `v ‖ r ‖ s` when ECDSA verifies `(r, s)` under a point of address `key`.

It also asks that `s` be low, and that `v` name the point `R` that verification rebuilds.

That point must have `x = r` and a `y` of parity `v`, which recovery needs.

Once the gas covers the verifier price, every signature from signing proves its claim.

Source: [EIP-8141][eip-8141], and SEC 1 v2 §4.1.4 and §4.1.6 for ECDSA.

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Execution.FrameTransactions

/-! ## The bytes of a proof -/

/-- The 65-byte proof `b ‖ r ‖ s` has size 65, first byte `b`, and words `r` and `s`. -/
private theorem proof_bytes (b : UInt8) {r s : Nat} (hr : r < 2 ^ 256) (hs : s < 2 ^ 256) :
    ∃ hsize : (⟨#[b]⟩ ++ ⟨(ByteOrder.toBE 32 r).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 s).toArray⟩ : ByteArray).size = 65,
      (⟨#[b]⟩ ++ ⟨(ByteOrder.toBE 32 r).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 s).toArray⟩ : ByteArray)[0]'(by omega) = b ∧
      (claimWord (⟨#[b]⟩ ++ ⟨(ByteOrder.toBE 32 r).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 s).toArray⟩) 1).toNat = r ∧
      (claimWord (⟨#[b]⟩ ++ ⟨(ByteOrder.toBE 32 r).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 s).toArray⟩) 33).toNat = s := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp
  · simp [claimWord, Vector.toList_toArray,
      show ∀ x : Nat, List.take 32 (ByteOrder.toBE 32 x).toList = (ByteOrder.toBE 32 x).toList from
        fun x => List.take_of_length_le (by rw [ByteOrder.length_toList_toBE])]
    simpa using hr
  · simp [claimWord, Vector.toList_toArray,
      show ∀ x : Nat, List.take 32 (ByteOrder.toBE 32 x).toList = (ByteOrder.toBE 32 x).toList from
        fun x => List.take_of_length_le (by rw [ByteOrder.length_toList_toBE])]
    simpa using hs

/-- The parity check of recovery on the id `v ≤ 1` asks that `a` have parity `v`. -/
private theorem parity_iff {a v : Nat} (hv : v ≤ 1) :
    decide (a % 2 = 1) = ((if v = 0 then 0 else 1 : Fin 2) == 1) ↔ a % 2 = v := by
  obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
  · simp only [↓reduceIte]
    constructor
    · intro h
      have h' : ¬a % 2 = 1 := by simpa using h
      omega
    · intro h
      simp [h]
  · simp

/-! ## Characterization of the secp256k1 verifier -/

/-- The secp256k1 verifier accepts a proof `v ‖ r ‖ s` of 65 bytes under five conditions:

- `v` is 0 or 1, and `s` is at most half the curve order;
- the key is the left-padded address of a point `Q = (qx, qy)`;
- ECDSA verifies `(r, s)` under `Q`;
- the point `(r, y)` lies on the curve, with `y` of parity `v`;
- that point is `(e / s) G + (r / s) Q`, the point `R` that verification rebuilds.

Here `e` is the message read as a number, and `G` the base point. -/
theorem secp256k1Verifier_eq_true_iff (key msg : Bytes32) (proof : ByteArray) :
    secp256k1Verifier key msg proof = true ↔
      ∃ hsize : proof.size = 65,
        (proof[0]'(by omega)).toNat ≤ 1 ∧
        Ecdsa.isLowS (claimWord proof 33).toNat = true ∧
        ∃ qx qy : Fp, key = (address qx qy).toU256.toBeBytes ∧
          Ecdsa.verify (.affine qx qy) msg (claimWord proof 1).toNat
            (claimWord proof 33).toNat = true ∧
          ∃ ry : Fp, (Point.affine (Fin.ofNat _ (claimWord proof 1).toNat) ry).isOnCurve = true ∧
            ry.val % 2 = (proof[0]'(by omega)).toNat ∧
            Point.toPoint (.affine (Fin.ofNat _ (claimWord proof 1).toNat) ry) =
              ((Ecdsa.hashToInt msg : ZMod Fn.modulus) / (claimWord proof 33).toNat) •
                  Point.toPoint Point.generator +
                (((claimWord proof 1).toNat : ZMod Fn.modulus) / (claimWord proof 33).toNat) •
                  Point.toPoint (.affine qx qy) := by
  unfold secp256k1Verifier
  by_cases hsize : proof.size = 65
  · rw [dite_eq_right (not_not.mpr hsize)]
    dsimp only
    constructor
    · intro h
      refine ⟨hsize, ?_⟩
      split at h
      · rename_i hguards
        obtain ⟨hv, -, -, -, hlow⟩ := hguards
        split at h
        · rename_i x y heq
          obtain ⟨hver, ry, hc, hpar, hR⟩ := Ecdsa.recover_eq_ok_iff_verify.mp heq
          exact ⟨hv, hlow, x, y, of_decide_eq_true h, hver, ry, hc, (parity_iff hv).mp hpar, hR⟩
        · cases h
      · cases h
    · rintro ⟨_, hv, hlow, qx, qy, hkey, hver, ry, hc, hpar, hR⟩
      have hrng := Ecdsa.verify_range hver
      have hrec := Ecdsa.recover_eq_ok_iff_verify.mpr ⟨hver, ry, hc, (parity_iff hv).mpr hpar, hR⟩
      rw [ite_eq_left ⟨hv, hrng.1.1, hrng.1.2, hrng.2.1, hlow⟩, hrec]
      simp [hkey]
  · simp [hsize]

/-- The secp256k1 verifier accepts only a 65-byte proof, for a left-padded address key. -/
theorem secp256k1Verifier_size_key {key msg : Bytes32} {proof : ByteArray}
    (h : secp256k1Verifier key msg proof = true) :
    proof.size = 65 ∧ ∃ owner : Address, key = U256.toBeBytes owner.toU256 := by
  obtain ⟨hsize, -, -, qx, qy, hkey, -⟩ := (secp256k1Verifier_eq_true_iff key msg proof).mp h
  exact ⟨hsize, address qx qy, hkey⟩

/-- The secp256k1 verifier accepts only a proof whose `s` is at most half the curve order.

So of a signature `(r, s)` and its twin `(r, n - s)`, it accepts at most one. -/
theorem isLowS_of_secp256k1Verifier {key msg : Bytes32} {proof : ByteArray}
    (h : secp256k1Verifier key msg proof = true) :
    Ecdsa.isLowS (claimWord proof 33).toNat = true := by
  obtain ⟨-, -, low, -⟩ := (secp256k1Verifier_eq_true_iff key msg proof).mp h
  exact low

/-! ## Completeness from recovery, verification and signing -/

/-- A low-`s` signature that recovers a key proves its claim once the gas covers the price.

The key of the claim is the address of the recovered key, and the proof starts with the id. -/
theorem proveWithProtocolVerifier_secp256k1_of_recover {verifiers : ProofVerifiers}
    {msg : Bytes32} {r s gas : Nat} {id : Fin 2} {qx qy : Fp}
    (hrec : Ecdsa.recover msg r s id = .ok (.affine qx qy))
    (hlow : Ecdsa.isLowS s = true) (hgas : SECP256K1_VERIFIER_GAS ≤ gas) :
    proveWithProtocolVerifier verifiers SECP256K1_VERIFIER (address qx qy).toU256.toBeBytes msg
      (⟨#[UInt8.ofNat id.val]⟩ ++ ⟨(ByteOrder.toBE 32 r).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 s).toArray⟩)
      gas = true := by
  have hrng := Ecdsa.recover_range hrec
  have hr256 : r < 2 ^ 256 := Nat.lt_trans hrng.1.2 (by decide)
  have hs256 : s < 2 ^ 256 := Nat.lt_trans hrng.2.2 (by decide)
  obtain ⟨hsize, h0, h1, h33⟩ := proof_bytes (UInt8.ofNat id.val) hr256 hs256
  have hprice : protocolVerifierGas SECP256K1_VERIFIER = some SECP256K1_VERIFIER_GAS := by decide
  have hid : (if (UInt8.ofNat id.val).toNat = 0 then 0 else 1 : Fin 2) = id := by
    fin_cases id <;> rfl
  have hv : (UInt8.ofNat id.val).toNat ≤ 1 := by
    fin_cases id <;> decide
  simp only [proveWithProtocolVerifier, hprice, ite_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hgas, ?_⟩
  unfold secp256k1Verifier
  rw [dite_eq_right (not_not.mpr hsize)]
  simp only [h0, h1, h33, hid, hrec]
  rw [ite_eq_left ⟨hv, hrng.1.1, hrng.1.2, hrng.2.1, hlow⟩]
  simp

/-- A verified low-`s` signature proves its claim under one of the two ids, with enough gas.

The bound `p ≤ r + n` leaves out about `2^128` values of `r`, whose `R` may have `x = r + n`. -/
theorem proveWithProtocolVerifier_secp256k1_of_verify {verifiers : ProofVerifiers}
    {msg : Bytes32} {r s gas : Nat} {qx qy : Fp}
    (hv : Ecdsa.verify (.affine qx qy) msg r s = true) (hlow : Ecdsa.isLowS s = true)
    (hp : Fp.modulus ≤ r + Fn.modulus) (hgas : SECP256K1_VERIFIER_GAS ≤ gas) :
    ∃ id : Fin 2,
      proveWithProtocolVerifier verifiers SECP256K1_VERIFIER (address qx qy).toU256.toBeBytes msg
        (⟨#[UInt8.ofNat id.val]⟩ ++ ⟨(ByteOrder.toBE 32 r).toArray⟩ ++
          ⟨(ByteOrder.toBE 32 s).toArray⟩)
        gas = true := by
  obtain ⟨id, hrec⟩ := Ecdsa.recover_of_verify hv hp
  exact ⟨id, proveWithProtocolVerifier_secp256k1_of_recover hrec hlow hgas⟩

/-- A signature from signing proves its claim when the gas covers the price.

The key of the claim is the address of the public key `sk G`. -/
theorem proveWithProtocolVerifier_secp256k1_of_sign {verifiers : ProofVerifiers}
    {sk r s : Fn} {odd : Bool} {msg : Bytes32} {gas : Nat} {qx qy : Fp}
    (hpub : Point.mul sk Point.generator = .affine qx qy)
    (hsign : Ecdsa.sign sk msg = .ok (r, s, odd)) (hgas : SECP256K1_VERIFIER_GAS ≤ gas) :
    proveWithProtocolVerifier verifiers SECP256K1_VERIFIER (address qx qy).toU256.toBeBytes msg
      (⟨#[if odd then 1 else 0]⟩ ++ ⟨(ByteOrder.toBE 32 r.val).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 s.val).toArray⟩)
      gas = true := by
  have hrec := Ecdsa.recover_sign_rfc6979 hsign
  rw [hpub] at hrec
  have h := proveWithProtocolVerifier_secp256k1_of_recover (verifiers := verifiers) (gas := gas)
    hrec (Ecdsa.isLowS_sign hsign) hgas
  cases odd <;> exact h

end EthLib.Execution.Evm
