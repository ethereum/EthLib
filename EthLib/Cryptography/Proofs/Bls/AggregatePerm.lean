module

public import EthLib.Cryptography.Proofs.Bls.SignaturesUnique
import EthLib.Base.Proofs.Forall2

/-!
# Proofs: the order of keys, and aggregates of verified signatures

A permutation of the keys leaves fast aggregate verification unchanged.

Signatures that each verify on one message aggregate to one that verifies under all their keys.

The source is [draft-04][draft-04], §2.8 and §3.3.4.

[draft-04]: https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Signatures

open scoped EthLib.Cryptography.Bls.Fr

/-! ## The scalar of a key -/

/-- A key that passes key validation represents a multiple of `g1`. -/
private theorem exists_represents_of_keyValidatePoint {bytes : Vector UInt8 48} {P : G1}
    (valid : G1.keyValidatePoint bytes = .ok P) : ∃ a, G1.Represents P a := by
  obtain ⟨-, hPv, -, hPr⟩ := G1.keyValidatePoint_eq_ok_iff.mp valid
  exact (G1.inSubgroup_iff_exists_represents hPv).mp
    ((G1.inSubgroup_iff_modulus_smul_eq_zero hPv).mpr hPr)

open Classical in
/-- The scalar of the multiple of `g1` that a key encodes, or zero for a key that fails validation.
-/
private noncomputable def keyScalar (key : BLSPubkey) : Fr :=
  if h : ∃ P a, G1.keyValidatePoint key.bytes = .ok P ∧ G1.Represents P a then
    h.choose_spec.choose
  else 0

/-- A key that passes key validation represents its scalar. -/
private theorem represents_keyScalar {key : BLSPubkey} {P : G1}
    (valid : G1.keyValidatePoint key.bytes = .ok P) : G1.Represents P (keyScalar key) := by
  obtain ⟨a, ha⟩ := exists_represents_of_keyValidatePoint valid
  have h : ∃ P a, G1.keyValidatePoint key.bytes = .ok P ∧ G1.Represents P a := ⟨P, a, valid, ha⟩
  rw [keyScalar, dite_eq_left h]
  obtain ⟨chosen, represents⟩ := h.choose_spec.choose_spec
  obtain rfl : h.choose = P := Except.ok.inj (chosen.symm.trans valid)
  exact represents

/-! ## The sum of the keys -/

/-- The fold of the key sum fails unless every key passes key validation. -/
private theorem valid_of_foldlM_addPubkeyPoint {keys : List BLSPubkey} {index : Nat}
    {acc R : G1} (summed : (keys.zipIdx index).foldlM addPubkeyPoint acc = .ok R) :
    ∀ key ∈ keys, ∃ P, G1.keyValidatePoint key.bytes = .ok P := by
  induction keys generalizing index acc with
  | nil => simp
  | cons key rest ih =>
    rw [List.zipIdx_cons, List.foldlM_cons] at summed
    cases valid : G1.keyValidatePoint key.bytes with
    | error e => simp [addPubkeyPoint, valid, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at summed
    | ok P =>
      simp only [addPubkeyPoint, valid, bind, Except.bind, pure, Except.pure] at summed
      intro other member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨P, valid⟩
      · exact ih summed other member

/-- When every key passes key validation, the fold of the key sum adds their scalars. -/
private theorem foldlM_addPubkeyPoint_ok {keys : List BLSPubkey}
    (valid : ∀ key ∈ keys, ∃ P, G1.keyValidatePoint key.bytes = .ok P) (index : Nat)
    {acc : G1} {a : Fr} (hacc : G1.Represents acc a) :
    ∃ R, (keys.zipIdx index).foldlM addPubkeyPoint acc = .ok R ∧
      G1.Represents R (a + (keys.map keyScalar).sum) := by
  induction keys generalizing index acc a with
  | nil => exact ⟨acc, rfl, by simpa using hacc⟩
  | cons key rest ih =>
    obtain ⟨P, hP⟩ := valid key List.mem_cons_self
    obtain ⟨R, hR, hRrep⟩ := ih (fun other member => valid other (List.mem_cons_of_mem _ member))
      (index + 1) (hacc.add (represents_keyScalar hP))
    refine ⟨R, ?_, ?_⟩
    · rw [List.zipIdx_cons, List.foldlM_cons]
      simp only [addPubkeyPoint, hP, bind, Except.bind, pure, Except.pure]
      exact hR
    · rw [List.map_cons, List.sum_cons, ← add_assoc]
      exact hRrep

/-- The key sum is a point of the sum of the scalars of the keys.

It has a value exactly when there is a key and every key passes key validation. -/
private theorem aggregatePubkeyPoint_iff {keys : List BLSPubkey} :
    (∃ P, aggregatePubkeyPoint keys.toArray = .ok P) ↔
      keys ≠ [] ∧ ∀ key ∈ keys, ∃ P, G1.keyValidatePoint key.bytes = .ok P := by
  unfold aggregatePubkeyPoint
  cases keys with
  | nil => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  | cons key rest =>
    simp only [List.isEmpty_toArray, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      Array.zipIdx_toArray, List.foldlM_toArray, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and]
    constructor
    · rintro ⟨P, summed⟩
      exact valid_of_foldlM_addPubkeyPoint summed
    · intro valid
      obtain ⟨R, hR, -⟩ := foldlM_addPubkeyPoint_ok valid 0 G1.represents_zero
      exact ⟨R, hR⟩

/-- A key sum that has a value represents the sum of the scalars of the keys. -/
private theorem represents_of_aggregatePubkeyPoint {keys : List BLSPubkey} {P : G1}
    (summed : aggregatePubkeyPoint keys.toArray = .ok P) :
    G1.Represents P (keys.map keyScalar).sum := by
  obtain ⟨-, valid⟩ := aggregatePubkeyPoint_iff.mp ⟨P, summed⟩
  obtain ⟨R, hR, hRrep⟩ := foldlM_addPubkeyPoint_ok valid 0 G1.represents_zero
  unfold aggregatePubkeyPoint at summed
  cases keys with
  | nil => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at summed
  | cons key rest =>
    simp only [List.isEmpty_toArray, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      Array.zipIdx_toArray, List.foldlM_toArray] at summed
    obtain rfl : R = P := Except.ok.inj (hR.symm.trans summed)
    simpa using hRrep

/-! ## Fast aggregate verification on the scalars -/

/-- The fast aggregate verification accepts exactly a signature of the key sum.

The keys pass key validation, and the signature decodes to the sum of their scalars times the hash.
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
      obtain rfl := Base.packBytes_injective packed
      obtain ⟨q, hq, hqp⟩ := G1.uncompress_compress hP.1
      obtain ⟨-, -, nonzeroPoint, -⟩ := G1.keyValidatePoint_eq_ok_iff.mp hP'
      obtain rfl : P' = q := Except.ok.inj ((G1.keyValidatePoint_eq_ok_iff.mp hP').1.symm.trans hq)
      apply nonzeroPoint
      rw [hqp, hP.2, zero, G1.toPoint_mul_generator, G1.ofFr_zero]
    · obtain ⟨P', hP', hP'rep⟩ := G1.keyValidatePoint_compress_of_represents hP zero
      rw [coreVerify_iff hP' hP'rep hQ hb]
      simp only [ne_eq, nonempty, not_false_eq_true, zero, true_and]
      exact ⟨fun verified => ⟨valid, verified⟩, And.right⟩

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

/-- Folding signatures that verify on one message adds the scalars of all of their keys.

The message hashes to `b • g2`. -/
private theorem foldlM_verified {message : ByteArray} {Q : G2} {b : Fr}
    (hQ : HashToCurve.hashToG2 message DST = .ok Q) (hb : G2.Represents Q b)
    {groups : List (List BLSPubkey)} {signatures : List BLSSignature}
    (verified : List.Forall₂ (fun keys signature =>
      fastAggregateVerify keys.toArray message signature = true) groups signatures)
    {acc : G2} {c : Fr} (hacc : G2.Represents acc c) :
    ∃ R, signatures.foldlM
        (fun agg sig => do
          let p ← G2.uncompress sig
          pure (G2.add agg p)) acc = .ok R ∧
      G2.Represents R (c + (groups.flatten.map keyScalar).sum * b) := by
  induction verified generalizing acc c with
  | nil => exact ⟨acc, rfl, by simpa using hacc⟩
  | cons head _ ih =>
    obtain ⟨-, -, -, R, hR, hRrep⟩ := (fastAggregateVerify_iff hQ hb).mp head
    obtain ⟨S, hS, hSrep⟩ := ih (hacc.add hRrep)
    refine ⟨S, ?_, ?_⟩
    · rw [List.foldlM_cons, hR]
      exact hS
    · rw [List.flatten_cons, List.map_append, List.sum_append]
      convert hSrep using 1
      ring

/-- Signatures that each verify on one message aggregate to one that verifies under all their keys.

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
  obtain ⟨S, hS, hSrep⟩ := foldlM_verified hQ hb verified G2.represents_zero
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
