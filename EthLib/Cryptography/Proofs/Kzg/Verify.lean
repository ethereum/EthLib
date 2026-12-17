module

public import EthLib.Cryptography.Proofs.Kzg.Quotient
public import EthLib.Cryptography.Proofs.Kzg.ValidateG1
import EthLib.Cryptography.Proofs.Bls.PairingAte

/-!
# Proofs: honest KZG proofs verify

The check of an opening of `c` at `z` to `y`, with proof `w`, holds when `c - y = w (τ - z)`.

This needs the secret `τ` of a well-formed setup.

An honest proof commits to the quotient `q = (p - p(z)) / (X - z)`, so the identity holds.

An accepted check of a blob also decodes its blob and points, and accepts at the challenge.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

open EthLib.Base (Bytes32)
open EthLib.Cryptography.Bls (G1 G2 Fr)
open EthLib.Cryptography.Kzg.Constants
open scoped EthLib.Cryptography.Bls.Fr
open Polynomial

/-- The scalar identity of the opening check. -/
private theorem opening_iff (c y w t z : Fr) :
    (c + (-y * 1 + z * w)) * -1 + w * t = 0 ↔ c - y = w * (t - z) := by
  constructor <;> intro h <;> linear_combination -h

/-- The check with `[s]_2` is the pairing check of its two pairs of points. -/
theorem verifyKzgProofWith_eq (s2 : G2) (C : G1) (z y : Fr) (P : G1) :
    verifyKzgProofWith s2 C z y P = Bls.pairingCheck
      #[(G1.add C (G1.mulAdd G1.generator (-y) P z), Bls.G2.neg G2.generator), (P, s2)] := by
  simp only [verifyKzgProofWith, verifyKzgProofLines, Bls.pairingCheck, negGeneratorLines,
    List.map_toArray, List.map_cons, List.map_nil]

/-- The check of a setup reads the lines of its point `[s]_2`. -/
theorem verifyKzgProofImpl_eq (s : TrustedSetup) (C : G1) (z y : Fr) (P : G1) :
    verifyKzgProofImpl s C z y P = verifyKzgProofWith (s.g2Monomial[1]'(by decide)) C z y P := by
  unfold verifyKzgProofImpl verifyKzgProofWith
  rw [s.sLines_eq]

/-- The check with `[τ]_2` accepts exactly when `c - y = w (τ - z)`.

Here the commitment represents `c • g1` and the proof `w • g1`. -/
theorem verifyKzgProofWith_iff {s2 : G2} {τ : Fr}
    (hs2 : G2.Represents s2 τ) {C P : G1} {c w : Fr}
    (hC : G1.Represents C c) (hP : G1.Represents P w) (z y : Fr) :
    verifyKzgProofWith s2 C z y P = true ↔ c - y = w * (τ - z) := by
  have hL := hC.add (G1.represents_generator.mulAdd hP (-y) z)
  have h := Bls.pairingLaws.two_pairs hL G2.represents_generator.neg hP hs2
  rw [verifyKzgProofWith_eq]
  exact h.trans (opening_iff c y w τ z)

/-- For a well-formed setup, the check accepts iff `c - y = w (τ - z)`. -/
theorem verifyKzgProofImpl_iff {s : TrustedSetup} {τ : Fr}
    (hs : s.WellFormed τ) {C P : G1} {c w : Fr}
    (hC : G1.Represents C c) (hP : G1.Represents P w) (z y : Fr) :
    verifyKzgProofImpl s C z y P = true ↔ c - y = w * (τ - z) := by
  have hs2 : G2.Represents (s.g2Monomial[1]'(by decide)) τ := by
    have h := hs.monomial_g2 ⟨1, by decide⟩
    simp only [Fin.getElem_fin, pow_one] at h
    exact h
  rw [verifyKzgProofImpl_eq]
  exact verifyKzgProofWith_iff hs2 hC hP z y

/-- The compressed encoding of a representative passes KZG validation.

The decoded point represents the same scalar. -/
theorem validateKzgG1Point_compressG1 {P : G1} {a : Fr} (h : G1.Represents P a) :
    ∃ Q, validateKzgG1Point (compressG1 P) = .ok Q ∧ G1.Represents Q a := by
  obtain ⟨Q, hu, hpt⟩ := G1.uncompress_compress h.1
  refine ⟨Q, validateKzgG1Point_eq_ok_iff.mpr ⟨hu, ?_⟩, G1.uncompress_valid hu, hpt.trans h.2⟩
  rw [hpt, h.2, G1.toPoint_mul_generator, G1.ofFr, ← mul_nsmul', mul_nsmul,
    G1.modulus_smul_generator, nsmul_zero]

/-- An opening whose scalars satisfy `c - y = w (τ - z)` verifies, from its bytes. -/
theorem verifyKzgProof_of_represents {s : TrustedSetup} {τ : Fr}
    (hs : s.WellFormed τ) {C P : G1} {c w z y : Fr} {zBytes : Bytes32}
    (hC : G1.Represents C c) (hP : G1.Represents P w) (hz : bytesToBlsField zBytes = .ok z)
    (hid : c - y = w * (τ - z)) :
    verifyKzgProof s (compressG1 C) zBytes (blsFieldToBytes y) (compressG1 P) = .ok true := by
  obtain ⟨C', hC', hrC⟩ := validateKzgG1Point_compressG1 hC
  obtain ⟨P', hP', hrP⟩ := validateKzgG1Point_compressG1 hP
  unfold verifyKzgProof
  rw [bytesToKzgCommitment_of_validateKzgG1Point hC', hz, bytesToBlsField_blsFieldToBytes,
    bytesToKzgProof_of_validateKzgG1Point hP']
  simp only [bind, Except.bind]
  rw [uncompressG1_of_validateKzgG1Point hC', uncompressG1_of_validateKzgG1Point hP']
  simp only [pure, Except.pure]
  rw [(verifyKzgProofImpl_iff hs hrC hrP z y).mpr hid]

/-- The proof that the computation returns represents the quotient at `τ`. -/
theorem represents_quotient {s : TrustedSetup} {τ : Fr} (hs : s.WellFormed τ)
    {poly Q : Polynomial} {z : Fr} (hQs : Q.size = FIELD_ELEMENTS_PER_BLOB)
    (hQv : ∀ i : Fin FIELD_ELEMENTS_PER_BLOB,
      Q[i.val]! = (quotientPoly poly z).eval (evalDomain i)) :
    G1.Represents (G1.msm s.g1LagrangeBrp.toArray Q) ((quotientPoly poly z).eval τ) := by
  have hq : interpolant Q = quotientPoly poly z :=
    interpolant_eq_of_eval (by
      have h := natDegree_quotientPoly_le poly z
      have h4 : FIELD_ELEMENTS_PER_BLOB = 4096 := rfl
      rw [h4] at h ⊢
      omega) hQv
  have h := represents_lagrange_msm hs hQs
  rw [hq] at h
  exact h

/-- The identity `p(τ) - p(z) = q(τ) (τ - z)`, from the exact division. -/
theorem eval_interpolant_sub (poly : Polynomial) (z τ : Fr) :
    (interpolant poly).eval τ - (interpolant poly).eval z =
      (quotientPoly poly z).eval τ * (τ - z) := by
  have h := congrArg (eval τ) (interpolant_sub_eq_mul poly z)
  simp only [eval_sub, eval_C, eval_mul, eval_X] at h
  exact h.trans (mul_comm _ _)

/-- **Honest proofs verify.**

For a well-formed setup, a proof that the computation returns verifies.

It holds for every point `z`, inside or outside the domain. -/
theorem verifyKzgProof_computeKzgProof {s : TrustedSetup} {τ : Fr}
    (hs : s.WellFormed τ) {blob : Blob} {C : KZGCommitment} {P : KZGProof}
    {zBytes yBytes : Bytes32}
    (hC : blobToKzgCommitment s blob = .ok C)
    (hP : computeKzgProof s blob zBytes = .ok (P, yBytes)) :
    verifyKzgProof s C.bytes zBytes yBytes P.bytes = .ok true := by
  cases hblob : blobToPolynomial blob with
  | error e =>
    have herr : blobToKzgCommitment s blob = .error e := by
      unfold blobToKzgCommitment
      rw [hblob]
      rfl
    rw [herr] at hC
    exact absurd hC (fun h => nomatch h)
  | ok poly =>
    have hsize := size_blobToPolynomial blob poly hblob
    rw [blobToKzgCommitment_eq_ok s hblob] at hC
    obtain rfl := Except.ok.inj hC
    cases hz : bytesToBlsField zBytes with
    | error e =>
      have herr : computeKzgProof s blob zBytes = .error e := by
        unfold computeKzgProof
        rw [hblob, hz]
        rfl
      rw [herr] at hP
      exact absurd hP (fun h => nomatch h)
    | ok z =>
      obtain ⟨Q, hQs, hQv, hImpl⟩ := computeKzgProofImpl_eq s hsize z
      have hcomp : computeKzgProof s blob zBytes =
          .ok (⟨compressG1 (G1.msm s.g1LagrangeBrp.toArray Q)⟩,
            blsFieldToBytes ((interpolant poly).eval z)) := by
        unfold computeKzgProof
        rw [hblob, hz]
        simp only [bind, Except.bind]
        rw [hImpl]
        rfl
      rw [hcomp] at hP
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hP)
      exact verifyKzgProof_of_represents hs (represents_lagrange_msm hs hsize)
        (represents_quotient hs hQs hQv) hz (eval_interpolant_sub poly z τ)

/-- For a blob that decodes, the proof computation accepts the commitment of the blob. -/
theorem computeBlobKzgProof_eq
    -- A setup that is well formed for a secret `τ`.
    {s : TrustedSetup} {τ : Fr} (hs : s.WellFormed τ)
    -- A blob that decodes to the evaluations `poly`.
    {blob : Blob} {poly : Polynomial} (hblob : blobToPolynomial blob = .ok poly) :
    -- Some evaluations `Q`, 4096 of them.
    ∃ Q : Polynomial, Q.size = FIELD_ELEMENTS_PER_BLOB ∧
      -- On the domain, `Q` is the quotient of the interpolant of `poly` at the blob challenge.
      (∀ i : Fin FIELD_ELEMENTS_PER_BLOB, Q[i.val]! =
        (quotientPoly poly (computeChallenge blob
          ⟨compressG1 (G1.msm s.g1LagrangeBrp.toArray poly)⟩)).eval (evalDomain i)) ∧
      -- Given the commitment of the blob, the computation returns the compressed commitment to `Q`.
      computeBlobKzgProof s blob (compressG1 (G1.msm s.g1LagrangeBrp.toArray poly)) =
        .ok ⟨compressG1 (G1.msm s.g1LagrangeBrp.toArray Q)⟩ := by
  have hsize := size_blobToPolynomial blob poly hblob
  obtain ⟨C', hC', -⟩ := validateKzgG1Point_compressG1 (represents_lagrange_msm hs (τ := τ) hsize)
  have hbytes : bytesToKzgCommitment (compressG1 (G1.msm s.g1LagrangeBrp.toArray poly)) =
      .ok ⟨compressG1 (G1.msm s.g1LagrangeBrp.toArray poly)⟩ := by
    refine bytesToKzgCommitment_ok_iff.mpr ⟨?_, rfl⟩
    rw [validateKzgG1_eq_validateKzgG1Point, hC']
    rfl
  obtain ⟨Q, hQs, hQv, hImpl⟩ := computeKzgProofImpl_eq s hsize
    (computeChallenge blob ⟨compressG1 (G1.msm s.g1LagrangeBrp.toArray poly)⟩)
  refine ⟨Q, hQs, hQv, ?_⟩
  unfold computeBlobKzgProof
  rw [hbytes, hblob]
  change (computeKzgProofImpl s poly _ >>= fun v => pure v.1) = _
  rw [hImpl]
  rfl

/-- For a blob that decodes, the commitment and the proof computations return no error. -/
theorem exists_blobToKzgCommitment_computeBlobKzgProof {s : TrustedSetup} {τ : Fr}
    (hs : s.WellFormed τ) {blob : Blob} {poly : Polynomial}
    (hblob : blobToPolynomial blob = .ok poly) :
    ∃ C P, blobToKzgCommitment s blob = .ok C ∧ computeBlobKzgProof s blob C.bytes = .ok P := by
  obtain ⟨Q, -, -, hcomp⟩ := computeBlobKzgProof_eq hs hblob
  exact ⟨_, _, blobToKzgCommitment_eq_ok s hblob, hcomp⟩

/-- **A valid opening of a blob at its Fiat-Shamir challenge, for the secret `τ`.**

The blob decodes to values `poly`.

The commitment and the proof pass KZG validation, as points that represent `c` and `w`.

Let `z` be the evaluation challenge of the blob and the commitment.

Then `c - p(z) = w (τ - z)` for the interpolant `p` of `poly`. -/
def BlobOpeningValid (τ : Fr) (blob : Blob) (commitment proof : Bytes48) : Prop :=
  -- The blob decodes to values `poly`.
  ∃ poly C c P w, blobToPolynomial blob = .ok poly ∧
    -- The commitment and the proof pass KZG validation, as points that represent `c` and `w`.
    validateKzgG1Point commitment = .ok C ∧ G1.Represents C c ∧
    validateKzgG1Point proof = .ok P ∧ G1.Represents P w ∧
    c - (interpolant poly).eval (computeChallenge blob ⟨commitment⟩) =
      w * (τ - computeChallenge blob ⟨commitment⟩)

/-- **An honestly computed blob commitment and proof form a valid opening.**

Let the setup be well-formed for the secret `τ`.

Let `blobToKzgCommitment` return `C`, and let `computeBlobKzgProof` return `P`.

Then `(blob, C, P)` is a valid blob opening at `τ`. -/
theorem blobOpeningValid_computeBlobKzgProof {s : TrustedSetup} {τ : Fr} (hs : s.WellFormed τ)
    {blob : Blob} {C : KZGCommitment} {P : KZGProof} (hC : blobToKzgCommitment s blob = .ok C)
    (hP : computeBlobKzgProof s blob C.bytes = .ok P) :
    BlobOpeningValid τ blob C.bytes P.bytes := by
  cases hblob : blobToPolynomial blob with
  | error e =>
    unfold blobToKzgCommitment at hC
    rw [hblob] at hC
    cases hC
  | ok poly =>
    rw [blobToKzgCommitment_eq_ok s hblob] at hC
    obtain rfl := Except.ok.inj hC
    obtain ⟨Q, hQs, hQv, hcomp⟩ := computeBlobKzgProof_eq hs hblob
    rw [hcomp] at hP
    obtain rfl := Except.ok.inj hP
    obtain ⟨C', hC', hrC'⟩ := validateKzgG1Point_compressG1
      (represents_lagrange_msm hs (τ := τ) (size_blobToPolynomial blob poly hblob))
    obtain ⟨P', hP', hrP'⟩ := validateKzgG1Point_compressG1 (represents_quotient hs hQs hQv)
    exact ⟨poly, C', _, P', _, hblob, hC', hrC', hP', hrP', eval_interpolant_sub poly _ τ⟩

/-- For a well-formed setup, a valid blob opening verifies. -/
theorem verifyBlobKzgProof_of_blobOpeningValid {s : TrustedSetup}
    {τ : Fr} (hs : s.WellFormed τ) {blob : Blob} {commitment proof : Bytes48}
    (h : BlobOpeningValid τ blob commitment proof) :
    verifyBlobKzgProof s blob commitment proof = .ok true := by
  obtain ⟨poly, C, c, P, w, hblob, hC, hrC, hP, hrP, hid⟩ := h
  unfold verifyBlobKzgProof
  rw [bytesToKzgCommitment_of_validateKzgG1Point hC, hblob,
    bytesToKzgProof_of_validateKzgG1Point hP]
  simp only [bind, Except.bind]
  rw [uncompressG1_of_validateKzgG1Point hC, uncompressG1_of_validateKzgG1Point hP]
  simp only [pure, Except.pure]
  rw [evaluatePolynomialInEvaluationForm_eq_interpolate poly _
    (size_blobToPolynomial blob poly hblob)]
  exact congrArg Except.ok ((verifyKzgProofImpl_iff hs hrC hrP _ _).mpr hid)

/-- An accepted check of a blob decodes the blob, the commitment and the proof.

The check of the decoded points then accepts at the challenge.

The value it checks there is the interpolant's value at the challenge. -/
theorem verifyBlobKzgProof_eq_ok_true {s : TrustedSetup} {blob : Blob}
    {commitment proof : Bytes48}
    (h : verifyBlobKzgProof s blob commitment proof = .ok true) :
    ∃ poly C P, blobToPolynomial blob = .ok poly ∧
      validateKzgG1Point commitment = .ok C ∧ validateKzgG1Point proof = .ok P ∧
      verifyKzgProofImpl s C (computeChallenge blob ⟨commitment⟩)
        ((interpolant poly).eval (computeChallenge blob ⟨commitment⟩)) P = true := by
  unfold verifyBlobKzgProof at h
  cases hC : validateKzgG1Point commitment with
  | error e =>
    rw [bytesToKzgCommitment_of_validateKzgG1Point_error hC] at h
    exact nomatch h
  | ok C =>
    rw [bytesToKzgCommitment_of_validateKzgG1Point hC] at h
    cases hblob : blobToPolynomial blob with
    | error e =>
      rw [hblob] at h
      exact nomatch h
    | ok poly =>
      rw [hblob] at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      rw [evaluatePolynomialInEvaluationForm_eq_interpolate poly _
        (size_blobToPolynomial blob poly hblob)] at h
      cases hP : validateKzgG1Point proof with
      | error e =>
        rw [bytesToKzgProof_of_validateKzgG1Point_error hP] at h
        exact nomatch h
      | ok P =>
        rw [bytesToKzgProof_of_validateKzgG1Point hP, uncompressG1_of_validateKzgG1Point hC] at h
        simp only at h
        rw [uncompressG1_of_validateKzgG1Point hP] at h
        exact ⟨poly, C, P, rfl, rfl, rfl, Except.ok.inj h⟩

/-- **Honest blob proofs verify.**

For a well-formed setup, a blob's proof verifies against its commitment. -/
theorem verifyBlobKzgProof_computeBlobKzgProof {s : TrustedSetup}
    {τ : Fr} (hs : s.WellFormed τ) {blob : Blob} {C : KZGCommitment} {P : KZGProof}
    (hC : blobToKzgCommitment s blob = .ok C)
    (hP : computeBlobKzgProof s blob C.bytes = .ok P) :
    verifyBlobKzgProof s blob C.bytes P.bytes = .ok true := by
  exact verifyBlobKzgProof_of_blobOpeningValid hs
    (blobOpeningValid_computeBlobKzgProof hs hC hP)

end EthLib.Cryptography.Kzg
