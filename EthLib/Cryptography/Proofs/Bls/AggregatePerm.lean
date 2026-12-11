module

public import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect
import EthLib.Base.Proofs.Forall2

/-!
# Proofs: the order of keys, and aggregates of verified signatures

A permutation of the keys leaves fast aggregate verification unchanged.

If it accepts some keys, it accepts any keys that pass key validation with the same scalar sum.

Signatures that each verify on the same message aggregate to one that verifies under all keys.

The source is [draft-04][draft-04], §2.8 and §3.3.4.

[draft-04]: https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Signatures

open scoped EthLib.Cryptography.Bls.Fr

/-! ## Fast aggregate verification on the scalars -/

/-- The fast aggregate verification accepts exactly a signature of the key sum.

The keys are nonempty and pass key validation, and their scalars do not sum to zero.

The signature decodes to the sum of their scalars times the hash.
-/
private theorem fastAggregateVerify_iff {keys : List BLSPubkey} {message : ByteArray}
    {signature : BLSSignature} {Q : G2} {b : Fr}
    (hQ : HashToCurve.hashToG2 message DST = .ok Q) (hb : G2.Represents Q b) :
    fastAggregateVerify keys.toArray message signature = true ↔
      keys ≠ [] ∧ (∀ key ∈ keys, ∃ P, G1.keyValidatePoint key.bytes = .ok P) ∧
        (keys.map keyScalar).sum ≠ 0 ∧
        ∃ R, G2.uncompress signature = .ok R ∧ G2.Represents R ((keys.map keyScalar).sum * b) := by
  -- The keys must be nonempty, pass key validation, and have scalars that do not sum to zero.
  --
  -- The signature must decode to `(s * b) • g2`, for the sum `s` of their scalars.
  unfold fastAggregateVerify
  cases summed : aggregatePubkeyPoint keys.toArray with
  | error e =>
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨nonempty, valid, -⟩
    obtain ⟨P, hP⟩ := aggregatePubkeyPoint_iff.mpr ⟨nonempty, valid⟩
    rw [summed] at hP
    cases hP
  | ok P =>
    obtain ⟨nonempty, valid⟩ := aggregatePubkeyPoint_iff.mp ⟨P, summed⟩
    have hP := represents_of_aggregatePubkeyPoint summed
    dsimp only
    unfold verify
    rw [pointToPubkey_eq]
    by_cases zero : (keys.map keyScalar).sum = 0
    · -- A key sum of zero is the point at infinity, which key validation rejects.
      refine iff_of_false (fun verified => ?_) fun ⟨_, _, nonzero, _⟩ => nonzero zero
      obtain ⟨v, packed, P', hP'⟩ := keyValidatePoint_of_coreVerify verified
      obtain rfl := Base.bytesOfVector_injective packed
      obtain ⟨q, hq, hqp⟩ := G1.uncompress_compress hP.1
      obtain ⟨-, -, nonzeroPoint, -⟩ := G1.keyValidatePoint_eq_ok_iff.mp hP'
      obtain rfl : P' = q := Except.ok.inj ((G1.keyValidatePoint_eq_ok_iff.mp hP').1.symm.trans hq)
      apply nonzeroPoint
      rw [hqp, hP.2, zero, G1.toPoint_mul_generator, G1.ofFr_zero]
    · obtain ⟨P', hP', hP'rep⟩ := G1.keyValidatePoint_compress_of_represents hP zero
      rw [coreVerify_iff hP' hP'rep hQ hb]
      simp only [ne_eq, nonempty, not_false_eq_true, zero, true_and]
      exact ⟨fun verified => ⟨valid, verified⟩, And.right⟩

/-- Fast aggregate verification that accepts some keys accepts any valid keys of the same sum.

Each of the other keys must pass key validation, and the scalars of both lists have one sum. -/
theorem fastAggregateVerify_of_keyScalar_sum_eq {keys keys' : List BLSPubkey}
    {message : ByteArray} {signature : BLSSignature}
    (valid : ∀ key ∈ keys', ∃ P, G1.keyValidatePoint key.bytes = .ok P)
    (sums : (keys'.map keyScalar).sum = (keys.map keyScalar).sum)
    (accepted : fastAggregateVerify keys.toArray message signature = true) :
    fastAggregateVerify keys'.toArray message signature = true := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  obtain ⟨-, -, nonzero, decodes⟩ := (fastAggregateVerify_iff hQ hb).mp accepted
  rw [← sums] at nonzero decodes
  -- The accepted sum is not zero, and no scalars sum to zero, so the other list holds a key.
  refine (fastAggregateVerify_iff hQ hb).mpr ⟨?_, valid, nonzero, decodes⟩
  rintro rfl
  exact nonzero (by simp)

/-! ## The order of the keys -/

/-- Permuting the public keys leaves fast aggregate verification unchanged. -/
theorem fastAggregateVerify_perm {keys keys' : List BLSPubkey} (perm : keys.Perm keys')
    (message : ByteArray) (signature : BLSSignature) :
    fastAggregateVerify keys.toArray message signature =
      fastAggregateVerify keys'.toArray message signature := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  -- Both sides read the keys only through their set and the sum of their scalars.
  refine Bool.eq_iff_iff.mpr ?_
  rw [fastAggregateVerify_iff hQ hb, fastAggregateVerify_iff hQ hb, (perm.map keyScalar).sum_eq]
  have nilIff : keys = [] ↔ keys' = [] :=
    ⟨fun empty => by subst empty; exact perm.symm.eq_nil,
      fun empty => by subst empty; exact perm.eq_nil⟩
  simp only [ne_eq, perm.mem_iff, nilIff]

/-- Permuting honest public keys leaves fast aggregate verification unchanged. -/
theorem fastAggregateVerify_skToPk_perm {keys keys' : List SecretKey}
    (perm : keys.Perm keys') (msg : ByteArray) (sig : BLSSignature) :
    fastAggregateVerify (keys.map skToPk).toArray msg sig =
      fastAggregateVerify (keys'.map skToPk).toArray msg sig :=
  fastAggregateVerify_perm (perm.map skToPk) msg sig

/-! ## Aggregates of verified signatures -/

/-- Signatures that each verify on the same message aggregate to one that verifies under all keys.

Their aggregate must not be the point at infinity, and the keys need no condition. -/
theorem fastAggregateVerify_aggregate_of_verified {groups : List (List BLSPubkey)}
    {signatures : List BLSSignature} {message : ByteArray} {signature : BLSSignature}
    (verified : List.Forall₂ (fun keys signature =>
      fastAggregateVerify keys.toArray message signature = true) groups signatures)
    (aggregated : aggregate signatures.toArray = .ok signature)
    (apart : signature ≠ G2_POINT_AT_INFINITY) :
    fastAggregateVerify groups.flatten.toArray message signature = true := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  -- The aggregate is the encoding of the sum of the points of the signatures.
  have decoded : List.Forall₂ (fun keys signature => ∃ R, G2.uncompress signature = .ok R ∧
      G2.Represents R ((keys.map keyScalar).sum * b)) groups signatures :=
    verified.imp fun _ _ verifies => by
      obtain ⟨-, -, -, decodes⟩ := (fastAggregateVerify_iff hQ hb).mp verifies
      exact decodes
  obtain ⟨S, hS, hSrep⟩ := foldlM_uncompress_add _ decoded G2.represents_zero
  rw [List.sum_map_mul_right, sum_map_sum_flatten] at hSrep
  have nonempty : signatures ≠ [] := by
    rintro rfl
    simp [aggregate, throw, throwThe, MonadExceptOf.throw] at aggregated
  have encoded : signature = pointToSignature S := by
    unfold aggregate at aggregated
    rw [ite_eq_right (by cases signatures with
      | nil => exact absurd rfl nonempty
      | cons _ _ => exact Bool.false_ne_true)] at aggregated
    simp only [List.foldlM_toArray] at aggregated
    rw [hS] at aggregated
    exact (Except.ok.inj aggregated).symm
  rw [zero_add] at hSrep
  -- The aggregate is the sum of the scalars of all the keys times the hash.
  --
  -- So a key sum of zero would make the aggregate the point at infinity.
  have nonzero : (groups.flatten.map keyScalar).sum ≠ 0 := by
    intro zero
    apply apart
    rw [encoded, pointToSignature_eq, G2_POINT_AT_INFINITY, G2.compress_eq_infinityBytes_iff,
      G2.isInfinity_eq_true_iff_toPoint_eq_zero hSrep.1, hSrep.2, zero, zero_mul,
      G2.toPoint_mul_generator, G2.ofFr_zero]
  -- Each group of keys is nonempty and passes key validation, since its signature verifies.
  have each : ∀ keys ∈ groups,
      keys ≠ [] ∧ ∀ key ∈ keys, ∃ P, G1.keyValidatePoint key.bytes = .ok P := by
    intro keys member
    obtain ⟨signature', -, verifies⟩ := Base.exists_mem_of_forall₂ verified member
    obtain ⟨keysNonempty, valid, -⟩ := (fastAggregateVerify_iff hQ hb).mp verifies
    exact ⟨keysNonempty, valid⟩
  obtain ⟨R, hR, -, hRrep⟩ := G2.uncompress_compress_of_represents hSrep
  refine (fastAggregateVerify_iff hQ hb).mpr ⟨?_, ?_, nonzero, R, ?_, hRrep⟩
  · -- Some signature has a group, and that group has a key.
    obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    obtain ⟨keys, others, -, -, rfl⟩ := List.forall₂_cons_right_iff.mp verified
    intro empty
    exact (each keys List.mem_cons_self).1
      (List.flatten_eq_nil_iff.mp empty keys List.mem_cons_self)
  · intro key member
    obtain ⟨keys, inGroups, inKeys⟩ := List.mem_flatten.mp member
    exact (each keys inGroups).2 key inKeys
  · rw [encoded, pointToSignature_eq]
    exact hR

end EthLib.Cryptography.Bls.Signatures
