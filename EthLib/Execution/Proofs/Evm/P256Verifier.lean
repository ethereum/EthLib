module

public import EthLib.Cryptography.Secp256r1.Sign
public import EthLib.Execution.Evm.ProtocolVerifiers
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.Bytes
import EthLib.Cryptography.Proofs.Secp256r1.Sign
import EthLib.Execution.Proofs.Evm.Precompiles.P256Verify

/-!
# Proofs: the P-256 protocol verifier of EIP-8141

It accepts a 128-byte proof when the key is the address of the proof's point and ECDSA verifies.

Unlike the precompile of EIP-7951, it rejects every signature with `s` above half the curve order.

Once the gas covers the verifier price, every low-`s` signature from signing proves its claim.

With `s` normalized to the lower half and enough gas, every signature from signing proves its claim.

Source: [EIP-8141][eip-8141] and [EIP-7951][eip-7951].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#protocol-verifiers
[eip-7951]: https://github.com/ethereum/EIPs/blob/b55cdb0ee78a696327cf76d1c5cf8088d73499ca/EIPS/eip-7951.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Cryptography.Secp256r1
open EthLib.Execution.FrameTransactions

/-! ## Big-endian words of an extracted slice -/

/-- Any extracted 32-byte slice reads back as a natural number without wrapping modulo `2^256`. -/
private theorem claimWord_toNat_eq_ofBE (bytes : ByteArray) (offset : Nat) :
    (claimWord bytes offset).toNat =
      ByteOrder.ofBE (bytes.extract offset (offset + 32)).data.toList := by
  unfold claimWord
  have hlen : (bytes.extract offset (offset + 32)).data.toList.length ≤ 32 := by
    rw [Array.length_toList, ← ByteArray.size, ByteArray.size_extract]
    omega
  have hpow : 256 ^ (bytes.extract offset (offset + 32)).data.toList.length ≤ 256 ^ 32 :=
    Nat.pow_le_pow_right (by decide) hlen
  have hlt : ByteOrder.ofBE (bytes.extract offset (offset + 32)).data.toList < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (ByteOrder.ofBE_lt _) (by simpa using hpow)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## Characterization of the P-256 verifier -/

/-- The P-256 verifier accepts a 128-byte proof under three conditions:

- `s` is at most half the curve order;
- the key is the left-padded Keccak-256 address of the public key coordinates;
- both coordinates lie below `p` and ECDSA verification accepts. -/
theorem p256Verifier_eq_true_iff (key msg : Bytes32) (proof : ByteArray) :
    p256Verifier key msg proof = true ↔
      proof.size = 128 ∧
        (claimWord proof 32).toNat ≤ Fn.modulus / 2 ∧
        key = U256.toBeBytes (Address.toU256
          ((Cryptography.Hash.Keccak.keccak256 (proof.extract 64 128)).drop 12)) ∧
        ∃ (hx : (claimWord proof 64).toNat < Fp.modulus)
          (hy : (claimWord proof 96).toNat < Fp.modulus),
          verify (.affine ⟨(claimWord proof 64).toNat, hx⟩ ⟨(claimWord proof 96).toNat, hy⟩)
            (ByteOrder.ofBE msg.toList) (claimWord proof 0).toNat (claimWord proof 32).toNat =
            true := by
  unfold p256Verifier
  by_cases hsize : proof.size = 128
  · simp only [hsize, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    have hmsgLen : msg.toList.length = 32 := msg.length_toList
    have hproofLen : proof.data.toList.length = 128 := by
      rw [Array.length_toList]
      exact hsize
    have htake0 : (msg.toList ++ proof.data.toList).take 32 = msg.toList := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop32 : ((msg.toList ++ proof.data.toList).drop 32).take 32 =
        (proof.extract 0 32).data.toList := by
      rw [List.drop_append, hmsgLen, List.drop_of_length_le (by omega), List.nil_append,
        Nat.sub_self, List.drop_zero, ByteArray.data_extract, Array.toList_extract,
        List.extract_eq_take_drop, List.drop_zero]
    have hdrop64 : ((msg.toList ++ proof.data.toList).drop 64).take 32 =
        (proof.extract 32 64).data.toList := by
      rw [List.drop_append, hmsgLen, List.drop_of_length_le (by omega), List.nil_append,
        ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    have hdrop96 : ((msg.toList ++ proof.data.toList).drop 96).take 32 =
        (proof.extract 64 96).data.toList := by
      rw [List.drop_append, hmsgLen, List.drop_of_length_le (by omega), List.nil_append,
        ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    have hdrop128 : (msg.toList ++ proof.data.toList).drop 128 =
        (proof.extract 96 128).data.toList := by
      rw [List.drop_append, hmsgLen, List.drop_of_length_le (by omega), List.nil_append,
        ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
      have hrem : (proof.data.toList.drop 96).length ≤ 128 - 96 := by
        rw [List.length_drop, hproofLen]
      exact (List.take_of_length_le hrem).symm
    have hw0 : ByteOrder.ofBE (((msg.toList ++ proof.data.toList).drop 32).take 32) =
        (claimWord proof 0).toNat := by
      rw [hdrop32, claimWord_toNat_eq_ofBE]
    have hw32 : ByteOrder.ofBE (((msg.toList ++ proof.data.toList).drop 64).take 32) =
        (claimWord proof 32).toNat := by
      rw [hdrop64, claimWord_toNat_eq_ofBE]
    have hw64 : ByteOrder.ofBE (((msg.toList ++ proof.data.toList).drop 96).take 32) =
        (claimWord proof 64).toNat := by
      rw [hdrop96, claimWord_toNat_eq_ofBE]
    have hw96 : ByteOrder.ofBE ((msg.toList ++ proof.data.toList).drop 128) =
        (claimWord proof 96).toNat := by
      rw [hdrop128, claimWord_toNat_eq_ofBE]
    constructor
    · intro h
      split at h
      · rename_i hguards
        obtain ⟨_, _, _, hlow, hkey⟩ := hguards
        rw [Precompiles.P256Verify.isValid_eq_true_iff] at h
        obtain ⟨hx, hy, hv⟩ := h
        have hx' : (claimWord proof 64).toNat < Fp.modulus := hw64 ▸ hx
        have hy' : (claimWord proof 96).toNat < Fp.modulus := hw96 ▸ hy
        have hpt :
            Point.affine ⟨ByteOrder.ofBE (((msg.toList ++ proof.data.toList).drop 96).take 32), hx⟩
              ⟨ByteOrder.ofBE ((msg.toList ++ proof.data.toList).drop 128), hy⟩ =
            Point.affine ⟨(claimWord proof 64).toNat, hx'⟩ ⟨(claimWord proof 96).toNat, hy'⟩ := by
          congr 1
          · exact Fin.ext hw64
          · exact Fin.ext hw96
        rw [hpt, htake0, hw0, hw32] at hv
        exact ⟨hlow, hkey, hx', hy', hv⟩
      · cases h
    · rintro ⟨hlow, hkey, hx, hy, hv⟩
      have hrng := verify_range hv
      rw [ite_eq_left ⟨hrng.1.1, hrng.1.2, hrng.2.1, hlow, hkey⟩,
        Precompiles.P256Verify.isValid_eq_true_iff]
      have hx' : ByteOrder.ofBE (((msg.toList ++ proof.data.toList).drop 96).take 32) <
          Fp.modulus := hw64.symm ▸ hx
      have hy' : ByteOrder.ofBE ((msg.toList ++ proof.data.toList).drop 128) <
          Fp.modulus := hw96.symm ▸ hy
      have hpt :
          Point.affine ⟨ByteOrder.ofBE (((msg.toList ++ proof.data.toList).drop 96).take 32), hx'⟩
            ⟨ByteOrder.ofBE ((msg.toList ++ proof.data.toList).drop 128), hy'⟩ =
          Point.affine ⟨(claimWord proof 64).toNat, hx⟩ ⟨(claimWord proof 96).toNat, hy⟩ := by
        congr 1
        · exact Fin.ext hw64
        · exact Fin.ext hw96
      refine ⟨hx', hy', ?_⟩
      rw [hpt, htake0, hw0, hw32]
      exact hv
  · simp [hsize]

/-- The P-256 verifier accepts only a 128-byte proof, for a key that is a left-padded address. -/
theorem p256Verifier_size_key {key msg : Bytes32} {proof : ByteArray}
    (h : p256Verifier key msg proof = true) :
    proof.size = 128 ∧ ∃ owner : Address, key = U256.toBeBytes owner.toU256 := by
  obtain ⟨hsize, -, hkey, -⟩ := (p256Verifier_eq_true_iff key msg proof).mp h
  exact ⟨hsize, _, hkey⟩

/-- The P-256 verifier accepts only a proof whose `s` is at most half the curve order. -/
theorem lowS_of_p256Verifier {key msg : Bytes32} {proof : ByteArray}
    (h : p256Verifier key msg proof = true) :
    (claimWord proof 32).toNat ≤ Fn.modulus / 2 := by
  obtain ⟨-, low, -⟩ := (p256Verifier_eq_true_iff key msg proof).mp h
  exact low

/-! ## Completeness from ECDSA verification and signing -/

/-- A verified low-`s` P-256 signature proves its claim once the gas covers the verifier price. -/
theorem proveWithProtocolVerifier_p256_of_verify {verifiers : ProofVerifiers}
    {qx qy : Fp} {msg : Bytes32} {r s gas : Nat}
    (hv : verify (.affine qx qy) (ByteOrder.ofBE msg.toList) r s = true)
    (hlow : s ≤ Fn.modulus / 2) (hgas : P256_VERIFIER_GAS ≤ gas) :
    proveWithProtocolVerifier verifiers P256_VERIFIER
      (U256.toBeBytes (Address.toU256 ((Cryptography.Hash.Keccak.keccak256
        (⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
          ⟨(ByteOrder.toBE 32 qy.val).toArray⟩)).drop 12)))
      msg
      (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 qy.val).toArray⟩)
      gas = true := by
  have hrng := verify_range hv
  have hr256 : r < 2 ^ 256 := Nat.lt_trans hrng.1.2 (by decide)
  have hs256 : s < 2 ^ 256 := Nat.lt_trans hrng.2.2 (by decide)
  have hsize : (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qy.val).toArray⟩ : ByteArray).size = 128 := by
    simp
  have hword0 : (claimWord (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qy.val).toArray⟩) 0).toNat = r := by
    simp [claimWord, Vector.toList_toArray,
      show ∀ x : Nat, List.take 32 (ByteOrder.toBE 32 x).toList = (ByteOrder.toBE 32 x).toList from
        fun x => List.take_of_length_le (by rw [ByteOrder.length_toList_toBE])]
    simpa using hr256
  have hword32 : (claimWord (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qy.val).toArray⟩) 32).toNat = s := by
    simp [claimWord, Vector.toList_toArray,
      show ∀ x : Nat, List.take 32 (ByteOrder.toBE 32 x).toList = (ByteOrder.toBE 32 x).toList from
        fun x => List.take_of_length_le (by rw [ByteOrder.length_toList_toBE])]
    simpa using hs256
  have hpoint : (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
      ⟨(ByteOrder.toBE 32 qy.val).toArray⟩ : ByteArray).extract 64 128 =
      ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 qy.val).toArray⟩ := by
    have hassoc : (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 qy.val).toArray⟩ : ByteArray) =
        (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩) ++
          (⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 qy.val).toArray⟩) := by
      rw [ByteArray.append_assoc]
    rw [hassoc]
    apply ByteArray.extract_append_eq_right <;> simp
  have hvalid : Precompiles.P256Verify.isValid (msg.toList ++
      (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 qy.val).toArray⟩ : ByteArray).data.toList) = true := by
    have he : ByteOrder.ofBE msg.toList < 2 ^ 256 := by
      have h := ByteOrder.ofBE_lt msg.toList
      simpa using h
    have hcall := Precompiles.P256Verify.isValid_callData he hr256 hs256 qx qy
    rw [hv] at hcall
    have hlist : msg.toList ++
        (⟨(ByteOrder.toBE 32 r).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s).toArray⟩ ++
          ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
          ⟨(ByteOrder.toBE 32 qy.val).toArray⟩ : ByteArray).data.toList =
        (Precompiles.P256Verify.callData (ByteOrder.ofBE msg.toList) r s qx.val
          qy.val).data.toList := by
      simp [Precompiles.P256Verify.callData, Vector.toList_toArray]
    rw [hlist]
    exact hcall
  have hprice : protocolVerifierGas P256_VERIFIER = some P256_VERIFIER_GAS := by decide
  have hne : ¬P256_VERIFIER = SECP256K1_VERIFIER := by decide
  simp only [proveWithProtocolVerifier, hprice, hne, ite_false, ite_true, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨hgas, ?_⟩
  unfold p256Verifier
  rw [ite_eq_right (by omega), hword0, hword32, hpoint,
    ite_eq_left ⟨hrng.1.1, hrng.1.2, hrng.2.1, hlow, rfl⟩]
  exact hvalid

/-- A low-`s` signature from P-256 signing proves its claim when the gas covers the price. -/
theorem proveWithProtocolVerifier_p256_of_sign {verifiers : ProofVerifiers} {d r s : Fn}
    {msg : Bytes32} {gas : Nat} {qx qy : Fp}
    (hpub : Point.mul d Point.generator = .affine qx qy)
    (hsign : Ecdsa.sign d msg = some (r, s))
    (hlow : s.val ≤ Fn.modulus / 2)
    (hgas : P256_VERIFIER_GAS ≤ gas) :
    proveWithProtocolVerifier verifiers P256_VERIFIER
      (U256.toBeBytes (Address.toU256 ((Cryptography.Hash.Keccak.keccak256
        (⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
          ⟨(ByteOrder.toBE 32 qy.val).toArray⟩)).drop 12)))
      msg
      (⟨(ByteOrder.toBE 32 r.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 s.val).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 qy.val).toArray⟩)
      gas = true := by
  have hv := hpub ▸ Ecdsa.verify_sign_of_sign hsign
  exact proveWithProtocolVerifier_p256_of_verify hv hlow hgas

/-- A P-256 signature with `s` normalized to the lower half proves its claim with enough gas. -/
theorem proveWithProtocolVerifier_p256_of_sign_lowS {verifiers : ProofVerifiers} {d r s : Fn}
    {msg : Bytes32} {gas : Nat} {qx qy : Fp}
    (hpub : Point.mul d Point.generator = .affine qx qy)
    (hsign : Ecdsa.sign d msg = some (r, s))
    (hgas : P256_VERIFIER_GAS ≤ gas) :
    let lowS := if s.val ≤ Fn.modulus / 2 then s.val else Fn.modulus - s.val
    proveWithProtocolVerifier verifiers P256_VERIFIER
      (U256.toBeBytes (Address.toU256 ((Cryptography.Hash.Keccak.keccak256
        (⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++
          ⟨(ByteOrder.toBE 32 qy.val).toArray⟩)).drop 12)))
      msg
      (⟨(ByteOrder.toBE 32 r.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 lowS).toArray⟩ ++
        ⟨(ByteOrder.toBE 32 qx.val).toArray⟩ ++ ⟨(ByteOrder.toBE 32 qy.val).toArray⟩)
      gas = true := by
  dsimp only
  have hv := hpub ▸ Ecdsa.verify_sign_of_sign hsign
  by_cases hlow : s.val ≤ Fn.modulus / 2
  · simp only [hlow, ↓reduceIte]
    exact proveWithProtocolVerifier_p256_of_verify hv hlow hgas
  · simp only [hlow, ↓reduceIte]
    have hrng := verify_range hv
    have hodd : Fn.modulus = 2 * (Fn.modulus / 2) + 1 := by decide
    have hlowNeg : Fn.modulus - s.val ≤ Fn.modulus / 2 := by omega
    have hvNeg : verify (.affine qx qy) (ByteOrder.ofBE msg.toList) r.val (Fn.modulus - s.val) =
        true := by
      rw [verify_neg_s _ _ _ hrng.2]
      exact hv
    exact proveWithProtocolVerifier_p256_of_verify hvNeg hlowNeg hgas

end EthLib.Execution.Evm
