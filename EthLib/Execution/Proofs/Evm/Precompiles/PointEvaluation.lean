module

public import EthLib.Execution.Evm.Precompiles.PointEvaluation
public import EthLib.Cryptography.Proofs.Kzg.Binding
public import EthLib.Cryptography.Proofs.Kzg.TrustedSetup
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.MapM

/-!
# Proofs: `Evm.Precompiles.PointEvaluation`

- A call succeeds exactly when four checks pass:
  - The call data has 192 bytes.
  - The gas covers 50000.
  - The versioned hash names the commitment.
  - The proof verifies.
- Every successful call returns the same 64 bytes: 4096, then the BLS12-381 group order.
- On the embedded setup, the check of the call is the KZG check of the cryptography layer.
- An accepted proof satisfies the opening equation `c - y = w (τ - z)` of a well-formed setup.
- A successful call reads `z` and `y` as integers below the BLS12-381 group order.
- A failed call reports its first failed check: length, gas, hash, then the proof check.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.PointEvaluation

open EthLib.Cryptography.Bls (Fr G1)
open EthLib.Base (Bytes32 bind_ok_iff mapError_ok_iff readBytes)
open EthLib.Cryptography.Kzg (VersionedHash kzgCommitmentToVersionedHash TrustedSetup Bytes48
  validateKzgG1Point bytesToBlsField)

/-- Call data of any other length than 192 bytes fails before the gas is charged. -/
theorem pointEvaluation_invalidInputLength {data : ByteArray} (hsize : data.size ≠ INPUT_BYTES) (gas : Nat) :
    pointEvaluation data gas = .error (.invalidInputLength data.size) := by
  simp [pointEvaluation, hsize]

/-- 192 bytes with less than 50000 gas run out of gas. -/
theorem pointEvaluation_outOfGas {data : ByteArray} (hsize : data.size = INPUT_BYTES) {gas : Nat}
    (hgas : gas < GAS_POINT_EVALUATION) :
    pointEvaluation data gas = .error (.outOfGas GAS_POINT_EVALUATION gas) := by
  simp [pointEvaluation, hsize, hgas, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A call succeeds exactly when every check passes, and then returns the success output. -/
theorem pointEvaluation_eq_ok_iff (data : ByteArray) (gas : Nat) (out : ByteArray) :
    -- The call returns the output `out`.
    pointEvaluation data gas = .ok out ↔
      -- The input is 192 bytes long, with the fields of the point evaluation precompile, EIP-4844.
      ∃ fits : data.size = INPUT_BYTES,
        -- The gas is at least 50000.
        GAS_POINT_EVALUATION ≤ gas ∧
        -- The versioned hash of the commitment, at byte 96, is the hash at byte 0.
        (kzgCommitmentToVersionedHash ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩).bytes
          = readBytes data 0 32 (by simp [fits, INPUT_BYTES]) ∧
        -- The verifier accepts the commitment, `z` at byte 32, `y` at byte 64 and the proof at 144.
        verifyKzgProof (readBytes data 96 48 (by simp [fits, INPUT_BYTES]))
          (readBytes data 32 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 64 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 144 48 (by simp [fits, INPUT_BYTES])) = .ok true ∧
        -- The output is the success output.
        out = successOutput := by
  unfold pointEvaluation
  by_cases fits : data.size = INPUT_BYTES
  · rw [dite_eq_left fits]
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    -- Each check, in order: it either fails the call or lets it go on.
    split
    · rename_i hgas
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro _ h
      omega
    split
    · rename_i hgas hhash
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro _ _ h
      exact absurd (congrArg VersionedHash.mk h) hhash
    rename_i hgas hhash
    split
    · rename_i e _
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro _ _ _ h
      simp_all
    · rename_i verified hverify
      cases verified
      · simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
        intro _ _ _ h
        simp_all
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
        constructor
        · intro h
          -- Equal versioned hashes have equal bytes.
          exact ⟨fits, by omega, congrArg (·.bytes) (Decidable.not_not.mp hhash), hverify, h.symm⟩
        · intro ⟨_, _, _, _, h⟩
          exact h.symm
  · rw [dite_eq_right fits]
    simp only [reduceCtorEq, false_iff, not_exists]
    intro h
    exact absurd h fits

/-- A successful call reads `z` and `y` as integers below `BLS_MODULUS`. -/
theorem scalar_encodings_canonical_of_pointEvaluation_eq_ok
    -- The call has the data `data`, the gas `gas` and the output `out`.
    {data : ByteArray} {gas : Nat} {out : ByteArray}
    -- The call succeeds with the output `out`.
    (h : pointEvaluation data gas = .ok out) :
    -- The input is 192 bytes long, as the point evaluation precompile of EIP-4844 reads it.
    ∃ fits : data.size = INPUT_BYTES,
      -- The point `z`, bytes 32 to 64, read big-endian, is less than `BLS_MODULUS`.
      EthLib.Base.ByteOrder.ofBE
        (readBytes data 32 32 (by simp [fits, INPUT_BYTES])).toList < Fr.modulus ∧
      -- The value `y`, bytes 64 to 96, read big-endian, is less than `BLS_MODULUS`.
      EthLib.Base.ByteOrder.ofBE
        (readBytes data 64 32 (by simp [fits, INPUT_BYTES])).toList < Fr.modulus := by
  obtain ⟨fits, -, -, hVerify, -⟩ := (pointEvaluation_eq_ok_iff data gas out).mp h
  unfold verifyKzgProof at hVerify
  -- The verifier decodes the commitment before the two scalars.
  obtain ⟨_, -, hScalars⟩ := bind_ok_iff.mp hVerify
  obtain ⟨_, hz, hRest⟩ := bind_ok_iff.mp hScalars
  obtain ⟨_, hy, -⟩ := bind_ok_iff.mp hRest
  obtain ⟨hzValue, hzBound⟩ := Fr.fromBytesBE_ok (mapError_ok_iff.mp hz)
  obtain ⟨hyValue, hyBound⟩ := Fr.fromBytesBE_ok (mapError_ok_iff.mp hy)
  exact ⟨fits, hzValue ▸ hzBound, hyValue ▸ hyBound⟩

/-- The order of the BLS12-381 groups, the value of `BLS_MODULUS` in EIP-4844. -/
theorem Fr_modulus : Fr.modulus = 52435875175126190479447740508185965837690552500527637822603658699938581184513 :=
  rfl

/-- The output, byte for byte: `4096` as a 32-byte word, then `BLS_MODULUS` as a 32-byte word. -/
theorem successOutput_eq :
    successOutput.data.toList =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10, 0x00,
       0x73, 0xed, 0xa7, 0x53, 0x29, 0x9d, 0x7d, 0x48, 0x33, 0x39, 0xd8, 0x08, 0x09, 0xa1, 0xd8, 0x05,
       0x53, 0xbd, 0xa4, 0x02, 0xff, 0xfe, 0x5b, 0xfe, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01] := by
  decide +kernel

/-- Two errors with one code come from one constructor. -/
theorem PointEvaluationError.code_injective (e₁ e₂ : PointEvaluationError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective PointEvaluationError.code

/-! ## The KZG check of the cryptography layer -/

/-- On the embedded setup, the check of the call agrees with the KZG check of the crypto layer.

The check of the call decodes `[tau]_2` alone.

The other one reads it from the decoded setup.

It assumes that the embedded setup decodes, as the other theorems about that setup do. -/
theorem verifyKzgProof_eq_ok_iff {s : TrustedSetup} (hs : TrustedSetup.ofHex = .ok s)
    (commitment : Bytes48) (z y : Bytes32) (proof : Bytes48) (b : Bool) :
    verifyKzgProof commitment z y proof = .ok b ↔
      Cryptography.Kzg.verifyKzgProof s commitment z y proof = .ok b := by
  unfold verifyKzgProof Cryptography.Kzg.verifyKzgProof
  -- `[tau]_2` decoded alone is point 1 of the decoded setup.
  rw [TrustedSetup.g2MonomialOfHex_eq hs 1 (by decide)]
  -- Both checks decode the commitment, `z`, `y`, then the proof, and fail on the same input.
  cases hC : validateKzgG1Point commitment with
  | error e =>
    rw [Cryptography.Kzg.bytesToKzgCommitment_of_validateKzgG1Point_error hC]
    simp [Except.mapError, bind, Except.bind]
  | ok C =>
    rw [Cryptography.Kzg.bytesToKzgCommitment_of_validateKzgG1Point hC]
    simp only [Except.mapError, bind, Except.bind, bytesToBlsField]
    cases hz : Fr.fromBytesBE z with
    | error e => simp
    | ok zF =>
      cases hy : Fr.fromBytesBE y with
      | error e => simp
      | ok yF =>
        cases hP : validateKzgG1Point proof with
        | error e =>
          rw [Cryptography.Kzg.bytesToKzgProof_of_validateKzgG1Point_error hP]
          simp
        | ok P =>
          -- Valid bytes decode to the points that validation returned.
          rw [Cryptography.Kzg.bytesToKzgProof_of_validateKzgG1Point hP]
          simp only
          rw [Cryptography.Kzg.uncompressG1_of_validateKzgG1Point hC,
            Cryptography.Kzg.uncompressG1_of_validateKzgG1Point hP]
          -- Both run the pairing check with point 1 of the `G2` setup as `[tau]_2`.
          simp only [pure, Except.pure, Cryptography.Kzg.verifyKzgProofImpl_eq, Except.ok.injEq]

/-- On the embedded setup, a call succeeds exactly when the KZG check of cryptography accepts. -/
theorem pointEvaluation_eq_ok_iff_kzg {s : TrustedSetup}
    -- The embedded trusted setup decodes to `s`.
    (hs : TrustedSetup.ofHex = .ok s)
    -- The call has the data `data`, the gas `gas` and the output `out`.
    (data : ByteArray) (gas : Nat) (out : ByteArray) :
    -- The call returns the output `out`.
    pointEvaluation data gas = .ok out ↔
      -- The input is 192 bytes long.
      ∃ fits : data.size = INPUT_BYTES,
        -- The gas is at least 50000.
        GAS_POINT_EVALUATION ≤ gas ∧
        -- The versioned hash of the commitment, at byte 96, is the hash at byte 0.
        (kzgCommitmentToVersionedHash ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩).bytes
          = readBytes data 0 32 (by simp [fits, INPUT_BYTES]) ∧
        -- The KZG check of the cryptography layer, on the setup `s`, accepts the four fields.
        Cryptography.Kzg.verifyKzgProof s (readBytes data 96 48 (by simp [fits, INPUT_BYTES]))
          (readBytes data 32 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 64 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 144 48 (by simp [fits, INPUT_BYTES])) = .ok true ∧
        -- The output is the success output.
        out = successOutput := by
  rw [pointEvaluation_eq_ok_iff]
  simp only [verifyKzgProof_eq_ok_iff hs]

/-- On the embedded setup, well formed for `τ`, a successful call opens the commitment. -/
theorem pointEvaluation_opening {s : TrustedSetup} {τ : Fr}
    -- The embedded trusted setup decodes to `s`.
    (hs : TrustedSetup.ofHex = .ok s)
    -- The setup `s` is well formed for the secret `τ` (assumption D3).
    (hw : s.WellFormed τ)
    -- The call has the data `data`, the gas `gas` and the output `out`.
    {data : ByteArray} {gas : Nat} {out : ByteArray}
    -- The call succeeds with the output `out`.
    (h : pointEvaluation data gas = .ok out) :
    -- The input is 192 bytes long, and there are points `C`, `P` and scalars `c`, `w`, `z`, `y`.
    ∃ fits : data.size = INPUT_BYTES, ∃ C P c w z y,
      -- The commitment, at byte 96, decodes to the point `C`.
      validateKzgG1Point (readBytes data 96 48 (by simp [fits, INPUT_BYTES])) = .ok C ∧
      -- The point `C` represents `c`.
      G1.Represents C c ∧
      -- The proof, at byte 144, decodes to the point `P`.
      validateKzgG1Point (readBytes data 144 48 (by simp [fits, INPUT_BYTES])) = .ok P ∧
      -- The point `P` represents `w`.
      G1.Represents P w ∧
      -- The field `z`, at byte 32, decodes to the element `z` of the scalar field.
      bytesToBlsField (readBytes data 32 32 (by simp [fits, INPUT_BYTES])) = .ok z ∧
      -- The field `y`, at byte 64, decodes to the element `y` of the scalar field.
      bytesToBlsField (readBytes data 64 32 (by simp [fits, INPUT_BYTES])) = .ok y ∧
      -- The equation `c - y = w (τ - z)` of a KZG opening of `c` at `z` to `y` holds.
      c - y = w * (τ - z) := by
  obtain ⟨fits, -, -, hv, -⟩ := (pointEvaluation_eq_ok_iff_kzg hs data gas out).mp h
  obtain ⟨C, P, z, y, hC, hP, hz, hy, hacc⟩ := Cryptography.Kzg.verifyKzgProof_eq_ok_true hv
  -- Points that pass KZG validation lie in the subgroup, so each represents a scalar.
  obtain ⟨c, hrC⟩ := Cryptography.Kzg.represents_of_validateKzgG1Point hC
  obtain ⟨w, hrP⟩ := Cryptography.Kzg.represents_of_validateKzgG1Point hP
  exact ⟨fits, C, P, c, w, z, y, hC, hrC, hP, hrP, hz, hy,
    (Cryptography.Kzg.verifyKzgProofImpl_iff hw hrC hrP z y).mp hacc⟩

/-! ## The first failed check -/

open EthLib.Base (bind_eq_error_iff mapError_eq_error_iff)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Kzg (verifyKzgProofWith)

section

variable {commitment : Bytes48} {z y : Bytes32} {proof : Bytes48}

/-- The verifier reports the commitment exactly when it fails validation. -/
theorem verifyKzgProof_eq_invalidCommitment_iff {c : Bytes48} :
    verifyKzgProof commitment z y proof = .error (.invalidCommitment c) ↔
      ∃ e, validateKzgG1Point commitment = .error e ∧ commitment = c := by
  simp [verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff,
    pure, Except.pure]

/-- After a valid commitment, the verifier reports the value of the first scalar out of range. -/
theorem verifyKzgProof_eq_invalidFieldElement_iff {value : Nat} :
    verifyKzgProof commitment z y proof = .error (.invalidFieldElement value) ↔
      ∃ C : G1, validateKzgG1Point commitment = .ok C ∧
        ((∃ e, Fr.fromBytesBE z = .error e ∧ EthLib.Base.ByteOrder.ofBE z.toList = value) ∨
          ∃ zF : Fr, Fr.fromBytesBE z = .ok zF ∧
            ∃ e, Fr.fromBytesBE y = .error e ∧
              EthLib.Base.ByteOrder.ofBE y.toList = value) := by
  simp [verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff,
    pure, Except.pure]

/-- After the commitment and scalars pass, the verifier reports the proof exactly when it fails. -/
theorem verifyKzgProof_eq_invalidProof_iff {p : Bytes48} :
    verifyKzgProof commitment z y proof = .error (.invalidProof p) ↔
      ∃ C : G1, validateKzgG1Point commitment = .ok C ∧
        ∃ zF : Fr, Fr.fromBytesBE z = .ok zF ∧
          ∃ yF : Fr, Fr.fromBytesBE y = .ok yF ∧
            ∃ e, validateKzgG1Point proof = .error e ∧ proof = p := by
  simp [verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff,
    pure, Except.pure]

/-- After the input decodes, the verifier reports a setup error exactly when `[tau]_2` fails. -/
theorem verifyKzgProof_eq_invalidTrustedSetup_iff :
    verifyKzgProof commitment z y proof = .error .invalidTrustedSetup ↔
      ∃ C : G1, validateKzgG1Point commitment = .ok C ∧
        ∃ zF : Fr, Fr.fromBytesBE z = .ok zF ∧
          ∃ yF : Fr, Fr.fromBytesBE y = .ok yF ∧
            ∃ P : G1, validateKzgG1Point proof = .ok P ∧
              ∃ e, TrustedSetup.g2MonomialOfHex 1 = .error e := by
  simp [verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff,
    pure, Except.pure]

/-- The verifier never reports a setup error.

It assumes that the embedded setup decodes, as the other theorems about that setup do. -/
theorem verifyKzgProof_ne_invalidTrustedSetup {s : TrustedSetup} (hs : TrustedSetup.ofHex = .ok s) :
    verifyKzgProof commitment z y proof ≠ .error .invalidTrustedSetup := by
  rw [Ne, verifyKzgProof_eq_invalidTrustedSetup_iff,
    TrustedSetup.g2MonomialOfHex_eq hs 1 (by decide)]
  simp

/-- The verifier returns a result exactly when all decoders succeed: their pairing check. -/
theorem verifyKzgProof_eq_ok_iff_decode {b : Bool} :
    -- The verifier returns the result `b`.
    verifyKzgProof commitment z y proof = .ok b ↔
      -- The commitment decodes to a point `C`.
      ∃ C : G1, validateKzgG1Point commitment = .ok C ∧
        -- The bytes of `z` decode to a scalar `zF`.
        ∃ zF : Fr, Fr.fromBytesBE z = .ok zF ∧
          -- The bytes of `y` decode to a scalar `yF`.
          ∃ yF : Fr, Fr.fromBytesBE y = .ok yF ∧
            -- The proof decodes to a point `P`.
            ∃ P : G1, validateKzgG1Point proof = .ok P ∧
              -- Point 1 of the `G2` setup decodes to `tau`, that is `[tau]_2`.
              ∃ tau : G2, TrustedSetup.g2MonomialOfHex 1 = .ok tau ∧
                -- The result is the pairing check on these values.
                verifyKzgProofWith tau C zF yF P = b := by
  simp [verifyKzgProof, bind_ok_iff, mapError_ok_iff, pure, Except.pure]

/-- Every verifier error comes from decoding an input or the trusted setup point.

It sums up the four characterizations of the decoding errors. -/
theorem verifyKzgProof_error_cases {err : PointEvaluationError}
    (h : verifyKzgProof commitment z y proof = .error err) :
    (∃ c, err = .invalidCommitment c) ∨ (∃ v, err = .invalidFieldElement v) ∨
      (∃ p, err = .invalidProof p) ∨ err = .invalidTrustedSetup := by
  cases err <;> simp <;>
    simp [verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff,
      pure, Except.pure] at h

end

/-- With the right length and enough gas, a hash mismatch reports both hashes. -/
theorem pointEvaluation_versionedHashMismatch {data : ByteArray} {gas : Nat}
    -- The input is 192 bytes long.
    (fits : data.size = INPUT_BYTES)
    -- The gas is at least 50000.
    (enough : GAS_POINT_EVALUATION ≤ gas)
    -- The versioned hash of the commitment, at byte 96, differs from the hash at byte 0.
    (mismatch : kzgCommitmentToVersionedHash
        ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩ ≠
        ⟨readBytes data 0 32 (by simp [fits, INPUT_BYTES])⟩) :
    -- The call fails with the hash mismatch, which reports the computed and the given hash.
    pointEvaluation data gas = .error (.versionedHashMismatch
      (kzgCommitmentToVersionedHash ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩)
      ⟨readBytes data 0 32 (by simp [fits, INPUT_BYTES])⟩) := by
  simp [pointEvaluation, fits, Nat.not_lt.mpr enough, mismatch, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-- A call reports the first error from its length, gas, hash or proof check. -/
theorem pointEvaluation_eq_error_iff (data : ByteArray) (gas : Nat)
    -- The value `err` is an error of the call.
    (err : PointEvaluationError) :
    -- The call fails with `err`, the error of the first failed check.
    pointEvaluation data gas = .error err ↔
      -- Either the input is not 192 bytes long, and the error carries its length.
      (data.size ≠ INPUT_BYTES ∧ err = .invalidInputLength data.size) ∨
      -- Or the input is 192 bytes long and the gas is less than 50000.
      (data.size = INPUT_BYTES ∧ gas < GAS_POINT_EVALUATION ∧
        -- The error then carries the price and the gas.
        err = .outOfGas GAS_POINT_EVALUATION gas) ∨
      -- Or the input is 192 bytes long.
      (∃ fits : data.size = INPUT_BYTES,
        -- The gas is at least 50000.
        GAS_POINT_EVALUATION ≤ gas ∧
        -- The hash `expected` is the versioned hash of the commitment, at byte 96.
        let expected := kzgCommitmentToVersionedHash
          ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩
        -- The hash `actual` is the hash at byte 0.
        let actual : VersionedHash := ⟨readBytes data 0 32 (by simp [fits, INPUT_BYTES])⟩
        -- The two hashes differ, and the error carries both.
        expected ≠ actual ∧ err = .versionedHashMismatch expected actual) ∨
      -- Or the input is 192 bytes long.
      (∃ fits : data.size = INPUT_BYTES,
        -- The gas is at least 50000.
        GAS_POINT_EVALUATION ≤ gas ∧
        -- The versioned hash of the commitment, at byte 96, is the hash at byte 0.
        kzgCommitmentToVersionedHash ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩ =
          ⟨readBytes data 0 32 (by simp [fits, INPUT_BYTES])⟩ ∧
        -- The value `verified` is the result of the verifier on the four other fields.
        let verified := verifyKzgProof (readBytes data 96 48 (by simp [fits, INPUT_BYTES]))
          (readBytes data 32 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 64 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 144 48 (by simp [fits, INPUT_BYTES]))
        -- The verifier fails with `err`, or it returns false and the proof is rejected.
        verified = .error err ∨ (verified = .ok false ∧ err = .proofRejected)) := by
  by_cases fits : data.size = INPUT_BYTES
  -- The call data has 192 bytes.
  · by_cases short : gas < GAS_POINT_EVALUATION
    -- The gas is below the price: the call runs out of gas.
    · rw [pointEvaluation_outOfGas fits short]
      simp [fits, short, Nat.not_le.mpr short, eq_comm]
    · have enough := Nat.le_of_not_gt short
      by_cases hash : kzgCommitmentToVersionedHash
          ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩ =
          ⟨readBytes data 0 32 (by simp [fits, INPUT_BYTES])⟩
      -- The hash matches: the error, if any, comes from the proof check.
      · unfold pointEvaluation
        rw [dite_eq_left fits]
        simp only [short, ↓reduceIte, bind, Except.bind,
          throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
        rw [ite_eq_right (not_not_intro hash)]
        cases hv : verifyKzgProof (readBytes data 96 48 (by simp [fits, INPUT_BYTES]))
            (readBytes data 32 32 (by simp [fits, INPUT_BYTES]))
            (readBytes data 64 32 (by simp [fits, INPUT_BYTES]))
            (readBytes data 144 48 (by simp [fits, INPUT_BYTES])) with
        | error e => simp [fits, enough, hash, hv]
        | ok b => cases b <;> simp [fits, enough, hash, hv, eq_comm]
      -- The hash differs: the call reports both hashes.
      · rw [pointEvaluation_versionedHashMismatch fits enough hash]
        simp [fits, short, enough, hash, eq_comm]
  -- Any other length fails before the gas is charged.
  · rw [pointEvaluation_invalidInputLength fits gas]
    simp [fits, eq_comm]

/-- The length error gives the size of the input and takes precedence over the gas check. -/
theorem pointEvaluation_eq_invalidInputLength_iff {data : ByteArray} {gas n : Nat} :
    pointEvaluation data gas = .error (.invalidInputLength n) ↔
      data.size ≠ INPUT_BYTES ∧ n = data.size := by
  simp [pointEvaluation_eq_error_iff, verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff,
    mapError_ok_iff, pure, Except.pure]

/-- The gas error gives the price and the gas supplied after the length check passes. -/
theorem pointEvaluation_eq_outOfGas_iff {data : ByteArray} {gas cost supplied : Nat} :
    pointEvaluation data gas = .error (.outOfGas cost supplied) ↔
      data.size = INPUT_BYTES ∧ gas < GAS_POINT_EVALUATION ∧
        cost = GAS_POINT_EVALUATION ∧ supplied = gas := by
  simp [pointEvaluation_eq_error_iff, verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff,
    mapError_ok_iff, pure, Except.pure]

/-- After the length and gas checks, the hash error gives both hashes exactly when they differ. -/
theorem pointEvaluation_eq_versionedHashMismatch_iff {data : ByteArray} {gas : Nat}
    -- The hashes `expected` and `actual` are the two that the error reports.
    {expected actual : VersionedHash} :
    -- The call fails with the hash mismatch on `expected` and `actual`.
    pointEvaluation data gas = .error (.versionedHashMismatch expected actual) ↔
      -- The input is 192 bytes long.
      ∃ fits : data.size = INPUT_BYTES,
        -- The gas is at least 50000.
        GAS_POINT_EVALUATION ≤ gas ∧
        -- The hash `computed` is the versioned hash of the commitment, at byte 96.
        let computed := kzgCommitmentToVersionedHash
          ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩
        -- The hash `given` is the hash at byte 0.
        let given : VersionedHash := ⟨readBytes data 0 32 (by simp [fits, INPUT_BYTES])⟩
        -- The two hashes differ.
        computed ≠ given ∧
        -- The error reports `computed` as `expected`.
        expected = computed ∧
        -- The error reports `given` as `actual`.
        actual = given := by
  simp [pointEvaluation_eq_error_iff, verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff,
    mapError_ok_iff, pure, Except.pure]

/-- A call rejects the proof exactly when the earlier checks pass and the verifier returns false. -/
theorem pointEvaluation_eq_proofRejected_iff {data : ByteArray} {gas : Nat} :
    -- The call fails with the rejected proof.
    pointEvaluation data gas = .error .proofRejected ↔
      -- The input is 192 bytes long.
      ∃ fits : data.size = INPUT_BYTES,
        -- The gas is at least 50000.
        GAS_POINT_EVALUATION ≤ gas ∧
        -- The versioned hash of the commitment, at byte 96, is the hash at byte 0.
        kzgCommitmentToVersionedHash ⟨readBytes data 96 48 (by simp [fits, INPUT_BYTES])⟩ =
          ⟨readBytes data 0 32 (by simp [fits, INPUT_BYTES])⟩ ∧
        -- The verifier returns false on the commitment, `z`, `y` and the proof.
        verifyKzgProof (readBytes data 96 48 (by simp [fits, INPUT_BYTES]))
          (readBytes data 32 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 64 32 (by simp [fits, INPUT_BYTES]))
          (readBytes data 144 48 (by simp [fits, INPUT_BYTES])) = .ok false := by
  simp [pointEvaluation_eq_error_iff, verifyKzgProof, bind_eq_error_iff, mapError_eq_error_iff,
    mapError_ok_iff, pure, Except.pure]

end EthLib.Execution.Evm.Precompiles.PointEvaluation
