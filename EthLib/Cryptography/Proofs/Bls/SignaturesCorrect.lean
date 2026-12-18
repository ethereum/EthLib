module

public import EthLib.Cryptography.Proofs.Bls.Signatures
public import EthLib.Cryptography.Proofs.Bls.Represents
public import EthLib.Cryptography.Proofs.Bls.KeyValidate
public import EthLib.Cryptography.Proofs.Bls.CofactorSubgroupLanding
public import EthLib.Base.Proofs.MapM
import EthLib.Cryptography.Proofs.Bls.PairingAte
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: honest BLS signatures verify

An honest signature passes verification.

So do an honest proof of possession and an aggregate of honest signatures.

The source is [draft-04][draft-04], §2.6 to §2.9 and §3.3.

[draft-04]: https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

open scoped EthLib.Cryptography.Bls.Fr

/-- The point at infinity represents `0 • g1`. -/
theorem G1.represents_zero : G1.Represents G1.zero 0 :=
  ⟨G1.valid_zero, by rw [G1.toPoint_zero, G1.toPoint_mul_generator, G1.ofFr_zero]⟩

/-- The point at infinity represents `0 • g2`. -/
theorem G2.represents_zero : G2.Represents G2.zero 0 :=
  ⟨G2.valid_zero, by rw [G2.toPoint_zero, G2.toPoint_mul_generator, G2.ofFr_zero]⟩

namespace Signatures

open EthLib.Base

/-- The scalar identity of a verification. -/
private theorem one_mul_add_neg_mul (a b : Fr) : 1 * (a * b) + -a * b = 0 := by
  ring

/-- The bytes of the public key of a point are its compression.

It is stated on a variable point, so the kernel never evaluates a compression. -/
theorem pointToPubkey_bytes (p : G1) :
    (⟨(pointToPubkey p).bytes.toArray⟩ : ByteArray) = bytesOfVector (G1.compress p) :=
  rfl

/-- The bytes of the signature of a point are its compression. -/
theorem pointToSignature_bytes (p : G2) :
    (⟨(pointToSignature p).toArray⟩ : ByteArray) = bytesOfVector (G2.compress p) :=
  rfl

/-- The bytes of the public key of a secret key are the compressed multiple of the generator. -/
theorem skToPk_bytes (sk : SecretKey) :
    (⟨(skToPk sk).bytes.toArray⟩ : ByteArray) =
      bytesOfVector (G1.compress (G1.mul G1.generator sk.val)) := by
  unfold skToPk
  exact pointToPubkey_bytes _

/-- The public key of a point is its compression. -/
theorem pointToPubkey_eq (p : G1) : pointToPubkey p = ⟨G1.compress p⟩ :=
  rfl

/-- The signature of a point is its compression. -/
theorem pointToSignature_eq (p : G2) : pointToSignature p = G2.compress p :=
  rfl

/-- The public key of a secret key is the compressed multiple of the generator. -/
theorem skToPk_eq (sk : SecretKey) : skToPk sk = ⟨G1.compress (G1.mul G1.generator sk.val)⟩ :=
  rfl

/-- A success passed on to a pure function gives its value. -/
theorem bind_ok_pure {ε α β : Type} (a : α) (f : α → β) :
    ((Except.ok a : Except ε α) >>= fun q => pure (f q)) = .ok (f a) :=
  rfl

/-- The core signature is the multiple of the hash by the secret key. -/
theorem coreSign_eq {msg dst : ByteArray} {Q : G2}
    (hQ : HashToCurve.hashToG2 msg dst = .ok Q) (sk : SecretKey) :
    coreSign sk msg dst = .ok (pointToSignature (G2.mul Q sk.val)) := by
  -- Rewrite the hash first, and close on variables, so the kernel never evaluates a point.
  unfold coreSign
  rw [hQ]
  exact bind_ok_pure Q fun q => pointToSignature (G2.mul q sk.val)

/-- The core verification accepts a key for `a • g1` and a signature for `(a * b) • g2`.

Here the message hashes to a representative of `b • g2`, and `a` is not zero. -/
theorem coreVerify_of_represents {P : G1} {S Q : G2} {a b : Fr}
    {msg dst : ByteArray} (hP : G1.Represents P a) (ha : a ≠ 0)
    (hQ : HashToCurve.hashToG2 msg dst = .ok Q) (hb : G2.Represents Q b)
    (hS : G2.Represents S (a * b)) :
    coreVerify (bytesOfVector (G1.compress P)) msg (bytesOfVector (G2.compress S)) dst = true := by
  obtain ⟨r, hr, hsub, hrep⟩ := G2.uncompress_compress_of_represents hS
  obtain ⟨P', hP', hP'rep⟩ := G1.keyValidatePoint_compress_of_represents hP ha
  have hcheck := (pairingLaws.two_pairs G1.represents_generator hrep hP'rep.neg hb).mpr
    (one_mul_add_neg_mul a b)
  unfold coreVerify
  -- Rewrite every discriminant first, or the kernel evaluates the hash on a variable message.
  rw [exactBytes?_bytesOfVector (G2.compress S)]
  dsimp only
  rw [hr, exactBytes?_bytesOfVector]
  dsimp only
  rw [hP', hQ]
  dsimp only
  -- Rewrite `true && _` first, so the kernel does not unfold the pairing check.
  rw [show signatureSubgroupCheck r = true from hsub, Bool.true_and]
  exact hcheck

/-- The scalar equation of a verification fixes the signature scalar. -/
private theorem eq_of_verify_scalars (c a b : Fr) (h : 1 * c + -a * b = 0) :
    c = a * b := by
  linear_combination h

/-- The core verification accepts exactly the signatures that decode to `(a * b) • g2`.

Here the key validates to a representative of `a • g1`, and the message hashes to `b • g2`. -/
theorem coreVerify_iff {pk : Vector UInt8 48} {sig : Vector UInt8 96} {msg dst : ByteArray}
    {P : G1} {Q : G2} {a b : Fr} (hP : G1.keyValidatePoint pk = .ok P) (hPa : G1.Represents P a)
    (hQ : HashToCurve.hashToG2 msg dst = .ok Q) (hb : G2.Represents Q b) :
    coreVerify (bytesOfVector pk) msg (bytesOfVector sig) dst = true ↔
      ∃ R, G2.uncompress sig = .ok R ∧ G2.Represents R (a * b) := by
  unfold coreVerify
  rw [exactBytes?_bytesOfVector sig]
  dsimp only
  cases hu : G2.uncompress sig with
  | error e => exact iff_of_false (fun h => by cases h) (fun ⟨R, hR, _⟩ => by cases hR)
  | ok R =>
    have hRv := G2.valid_of_uncompress hu
    -- Rewrite every discriminant first, or the kernel evaluates the hash on a variable message.
    rw [exactBytes?_bytesOfVector]
    dsimp only
    rw [hP, hQ]
    dsimp only
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      obtain ⟨c, hc⟩ := (signatureSubgroupCheck_iff hRv).mp h.1
      have hs := (pairingLaws.two_pairs G1.represents_generator hc hPa.neg hb).mp h.2
      exact ⟨R, rfl, eq_of_verify_scalars c a b hs ▸ hc⟩
    · rintro ⟨R', hR', hrep⟩
      obtain rfl : R = R' := Except.ok.inj hR'
      rw [show signatureSubgroupCheck R = true from (signatureSubgroupCheck_iff hRv).mpr ⟨_, hrep⟩,
        Bool.true_and]
      exact (pairingLaws.two_pairs G1.represents_generator hrep hPa.neg hb).mpr
        (one_mul_add_neg_mul a b)

/-- A key that passes the core verification passes key validation. -/
theorem keyValidatePoint_of_coreVerify {pk msg sig dst : ByteArray}
    (h : coreVerify pk msg sig dst = true) :
    ∃ v, bytesOfVector v = pk ∧ ∃ P, G1.keyValidatePoint v = .ok P := by
  unfold coreVerify at h
  -- A signature of another length than 96 bytes fails the verification.
  split at h
  · cases h
  split at h
  · cases h
  -- A key of another length than 48 bytes fails the verification.
  cases hx : exactBytes? 48 pk with
  | none => rw [hx] at h; simp at h
  | some v =>
    refine ⟨v, bytesOfVector_of_exactBytes? hx, ?_⟩
    cases hk : G1.keyValidatePoint v with
    | ok P => exact ⟨P, rfl⟩
    | error e =>
      rw [hx] at h
      dsimp only at h
      rw [hk] at h
      simp at h

/-- An honest core signature passes the core verification under the same tag. -/
theorem coreVerify_coreSign (sk : SecretKey) (msg dst : ByteArray) (hdst : dst.size ≠ 0) :
    ∃ sig, coreSign sk msg dst = .ok sig ∧
      coreVerify ⟨(skToPk sk).bytes.toArray⟩ msg ⟨sig.toArray⟩ dst = true := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup msg dst hdst
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  refine ⟨pointToSignature (G2.mul Q sk.val), ?_, ?_⟩
  · exact coreSign_eq hQ sk
  refine (congrArg₂ (fun pk sig => coreVerify pk msg sig dst = true) (skToPk_bytes sk)
    (pointToSignature_bytes _)).mpr ?_
  exact coreVerify_of_represents (G1.represents_mul_generator sk.val) sk.property hQ hb
    (hb.mul sk.val)

/-- An honest signature verifies. -/
theorem verify_sign (sk : SecretKey) (msg : ByteArray) :
    ∃ sig, sign sk msg = .ok sig ∧ verify (skToPk sk) msg sig = true :=
  coreVerify_coreSign sk msg DST DST_size_ne_zero

/-- An honest proof of possession verifies. -/
theorem popVerify_popProve (sk : SecretKey) :
    ∃ proof, popProve sk = .ok proof ∧
      popVerify (skToPk sk) proof = true :=
  coreVerify_coreSign sk _ POP_DST POP_DST_size_ne_zero

/-! ## Aggregation on one message -/

/-- The bytes of the public key of a secret key. -/
abbrev pkBytes (sk : SecretKey) : ByteArray := ⟨(skToPk sk).bytes.toArray⟩

/-- Folding one more term into a running sum is associative. -/
private theorem add_sum_cons (a x : Fr) (l : List Fr) :
    a + (x :: l).sum = a + x + l.sum := by
  rw [List.sum_cons]
  ring

/-- A sum of multiples of `b` is the sum of the factors times `b`. -/
private theorem sum_map_mul {α : Type} (l : List α) (f : α → Fr)
    (b : Fr) : 0 + (l.map fun x => f x * b).sum = (l.map f).sum * b := by
  rw [zero_add, List.sum_map_mul_right]

/-- Signing on one message is the multiple of its hash by the key. -/
private theorem sign_eq {msg : ByteArray} {Q : G2} (hQ : HashToCurve.hashToG2 msg DST = .ok Q)
    (sk : SecretKey) : sign sk msg = .ok (pointToSignature (G2.mul Q sk.val)) :=
  coreSign_eq hQ sk

/-- Signing each key of a list succeeds with the multiples of the hash. -/
private theorem mapM_sign {msg : ByteArray} {Q : G2} (hQ : HashToCurve.hashToG2 msg DST = .ok Q)
    (sks : List SecretKey) :
    sks.mapM (fun sk => sign sk msg) =
      .ok (sks.map fun sk => pointToSignature (G2.mul Q sk.val)) :=
  EthLib.Base.mapM_eq_ok_map fun sk _ => sign_eq hQ sk

/-- Folding signatures that decode to representatives of scalars adds those scalars. -/
theorem foldlM_uncompress_add
    -- A scalar for each item, a list of items and a list of signatures.
    {α : Type} (scalar : α → Fr) {items : List α}
    {signatures : List BLSSignature}
    -- Each signature decodes to a representative of the scalar of its item.
    (decoded : List.Forall₂ (fun item signature => ∃ R, G2.uncompress signature = .ok R ∧
      G2.Represents R (scalar item)) items signatures)
    -- The accumulator represents `a`.
    {acc : G2} {a : Fr} (hacc : G2.Represents acc a) :
    -- Decoding each signature and adding it to the accumulator succeeds with a point `R`.
    ∃ R, signatures.foldlM
        (fun agg sig => do
          let p ← G2.uncompress sig
          pure (G2.add agg p)) acc = .ok R ∧
      -- The point `R` represents `a` plus the sum of the scalars.
      G2.Represents R (a + (items.map scalar).sum) := by
  induction decoded generalizing acc a with
  | nil => exact ⟨acc, rfl, (congrArg (G2.Represents acc) (add_zero a)).mpr hacc⟩
  | cons head _ ih =>
    obtain ⟨r, hr, hrep⟩ := head
    obtain ⟨R, hR, hRrep⟩ := ih (hacc.add hrep)
    refine ⟨R, ?_, ?_⟩
    · -- Rewrite the decoding first, so the kernel never evaluates it.
      rw [List.foldlM_cons, hr]
      exact hR
    · rw [List.map_cons]
      exact (add_sum_cons a _ _) ▸ hRrep

/-- Summing the sums of groups sums all of their members. -/
theorem sum_map_sum_flatten {α : Type} (f : α → Fr) (groups : List (List α)) :
    (groups.map fun group => (group.map f).sum).sum = (groups.flatten.map f).sum := by
  rw [List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- Aggregation of honest signatures from an accumulator represents the running sum. -/
private theorem foldlM_aggregate
    -- A point and a scalar for each item.
    {α : Type} (pt : α → G2) (sc : α → Fr)
    -- The point of each item represents its scalar.
    (hpt : ∀ x, G2.Represents (pt x) (sc x))
    -- The list `l` holds the items, and the accumulator `acc` and the scalar `a` are given.
    (l : List α) {acc : G2} {a : Fr}
    -- The accumulator `acc` represents `a`.
    (hacc : G2.Represents acc a) :
    -- Decoding the signature of each point and adding it to `acc` succeeds with a point `R`.
    ∃ R, (l.map fun x => pointToSignature (pt x)).foldlM
        (fun agg sig => do
          let p ← G2.uncompress sig
          pure (G2.add agg p)) acc = .ok R ∧
      -- The point `R` represents `a` plus the sum of the scalars.
      G2.Represents R (a + (l.map sc).sum) := by
  refine foldlM_uncompress_add sc (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun x _ => ?_)) hacc
  obtain ⟨r, hr, -, hrep⟩ := G2.uncompress_compress_of_represents (hpt x)
  exact ⟨r, hr, hrep⟩

/-- The public key of a secret key is the compressed multiple of the generator. -/
theorem pkBytes_eq (sk : SecretKey) :
    pkBytes sk = bytesOfVector (G1.compress (G1.mul G1.generator sk.val)) :=
  skToPk_bytes sk

/-- Key validation accepts the public key of a secret key, as a representative of its scalar. -/
private theorem skToPk_checks (sk : SecretKey) :
    ∃ P, G1.keyValidatePoint (skToPk sk).bytes = .ok P ∧ G1.Represents P sk.val := by
  obtain ⟨P, hP, hrep⟩ := G1.keyValidatePoint_compress_mul sk.property
  exact ⟨P, hP, hrep⟩

/-- Adding a key that passes key validation adds its point. -/
private theorem addPubkeyPoint_ok {pk : BLSPubkey} {P : G1}
    (h : G1.keyValidatePoint pk.bytes = .ok P) (agg : G1) (i : Nat) :
    addPubkeyPoint agg (pk, i) = .ok (G1.add agg P) := by
  simp only [addPubkeyPoint, h]
  rfl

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
noncomputable def keyScalar (key : BLSPubkey) : Fr :=
  if h : ∃ P a, G1.keyValidatePoint key.bytes = .ok P ∧ G1.Represents P a then
    h.choose_spec.choose
  else 0

/-- A key that passes key validation represents its scalar. -/
theorem represents_keyScalar {key : BLSPubkey} {P : G1}
    (valid : G1.keyValidatePoint key.bytes = .ok P) : G1.Represents P (keyScalar key) := by
  obtain ⟨a, ha⟩ := exists_represents_of_keyValidatePoint valid
  have h : ∃ P a, G1.keyValidatePoint key.bytes = .ok P ∧ G1.Represents P a := ⟨P, a, valid, ha⟩
  rw [keyScalar, dite_eq_left h]
  obtain ⟨chosen, represents⟩ := h.choose_spec.choose_spec
  obtain rfl : h.choose = P := Except.ok.inj (chosen.symm.trans valid)
  exact represents

/-- The public key of a representative of `s • g1` has the scalar `s`.

For `s = 0` the key encodes the point at infinity, which fails key validation, and its scalar is 0.
-/
theorem keyScalar_pointToPubkey {R : G1} {s : Fr} (hR : G1.Represents R s) :
    keyScalar (pointToPubkey R) = s := by
  by_cases zero : s = 0
  · -- The point at infinity fails key validation, so the scalar is the fallback 0.
    subst zero
    unfold keyScalar
    split
    · rename_i passes
      obtain ⟨P, a, valid, -⟩ := passes
      obtain ⟨decoded, -, notInfinity, -⟩ := G1.keyValidatePoint_eq_ok_iff.mp valid
      -- The key decodes to a representative of `0 • g1`, which key validation rejects.
      obtain ⟨Q, hQ, represents⟩ := G1.uncompress_compress_of_represents hR
      change G1.uncompress (G1.compress R) = .ok P at decoded
      obtain rfl : Q = P := Except.ok.inj (hQ.symm.trans decoded)
      exact absurd (by rw [represents.2, G1.toPoint_mul_generator, G1.ofFr_zero]) notInfinity
    · rfl
  · -- A nonzero multiple passes key validation, at a point that represents `s`.
    obtain ⟨Q, valid, represents⟩ := G1.keyValidatePoint_compress_of_represents hR zero
    exact (represents_keyScalar valid).unique represents

/-- The scalar of the public key of a secret key is that secret key. -/
theorem keyScalar_skToPk (sk : SecretKey) : keyScalar (skToPk sk) = sk.val := by
  obtain ⟨P, hP, hrep⟩ := skToPk_checks sk
  exact (represents_keyScalar hP).unique hrep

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
      rw [addPubkeyPoint_ok valid] at summed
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
  | nil => exact ⟨acc, rfl, (congrArg (G1.Represents acc) (add_zero a)).mpr hacc⟩
  | cons key rest ih =>
    obtain ⟨P, hP⟩ := valid key List.mem_cons_self
    obtain ⟨R, hR, hRrep⟩ := ih (fun other member => valid other (List.mem_cons_of_mem _ member))
      (index + 1) (hacc.add (represents_keyScalar hP))
    refine ⟨R, ?_, ?_⟩
    · -- Rewrite with a step stated on a variable key, so the kernel never evaluates a public key.
      rw [List.zipIdx_cons, List.foldlM_cons, addPubkeyPoint_ok hP]
      exact hR
    · rw [List.map_cons]
      exact (add_sum_cons a _ _) ▸ hRrep

/-- The key sum has a value exactly when there is a key and every key passes key validation. -/
theorem aggregatePubkeyPoint_iff {keys : List BLSPubkey} :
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
theorem represents_of_aggregatePubkeyPoint {keys : List BLSPubkey} {P : G1}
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

/-- The key sum of honest public keys is a point of the sum of their secret keys.

The list must be nonempty, but its scalar sum may be zero. -/
theorem aggregatePubkeyPoint_skToPk (sks : List SecretKey) (hne : sks ≠ []) :
    ∃ P, aggregatePubkeyPoint (sks.map skToPk).toArray = .ok P ∧
      G1.Represents P (sks.map (·.val)).sum := by
  have valid : ∀ key ∈ sks.map skToPk, ∃ P, G1.keyValidatePoint key.bytes = .ok P := by
    intro key member
    obtain ⟨sk, -, rfl⟩ := List.mem_map.mp member
    obtain ⟨P, hP, -⟩ := skToPk_checks sk
    exact ⟨P, hP⟩
  obtain ⟨P, hP⟩ := aggregatePubkeyPoint_iff.mpr ⟨by simpa using hne, valid⟩
  -- The scalar of each honest key is its secret key.
  have scalars : (sks.map skToPk).map keyScalar = sks.map (·.val) := by
    rw [List.map_map]
    exact List.map_congr_left fun sk _ => keyScalar_skToPk sk
  exact ⟨P, hP, scalars ▸ represents_of_aggregatePubkeyPoint hP⟩

/-- The fast aggregate verification accepts honest keys and a signature for their sum.

The signature must represent `(sum_i sk_i * b) • g2`, where the message hashes to `b • g2`. -/
theorem fastAggregateVerify_of_represents {sks : List SecretKey}
    (hne : sks ≠ []) (hsum : (sks.map (·.val)).sum ≠ 0) {msg : ByteArray} {Q S : G2} {b : Fr}
    (hQ : HashToCurve.hashToG2 msg DST = .ok Q) (hb : G2.Represents Q b)
    (hS : G2.Represents S ((sks.map (·.val)).sum * b)) :
    fastAggregateVerify (sks.map skToPk).toArray msg (pointToSignature S) = true := by
  obtain ⟨P, hP, hPrep⟩ := aggregatePubkeyPoint_skToPk sks hne
  unfold fastAggregateVerify verify
  rw [hP]
  dsimp only
  rw [pointToSignature_eq]
  exact coreVerify_of_represents hPrep hsum hQ hb hS

/-- A point that represents a scalar has the public key of that multiple of `g1`. -/
private theorem pointToPubkey_eq_of_represents {P : G1} {s : Fr} (hP : G1.Represents P s) :
    pointToPubkey P = pointToPubkey (G1.mul G1.generator s) :=
  congrArg BLSPubkey.mk (G1.compress_congr hP.1 (G1.valid_mul G1.valid_generator s) hP.2)

/-- Fast verification of honest keys is verification under the key of their scalar sum.

The list must be nonempty, but its scalar sum may be zero. -/
theorem fastAggregateVerify_eq_verify (sks : List SecretKey) (hne : sks ≠ [])
    (msg : ByteArray) (sig : BLSSignature) :
    fastAggregateVerify (sks.map skToPk).toArray msg sig =
      verify (pointToPubkey (G1.mul G1.generator (sks.map (·.val)).sum)) msg sig := by
  obtain ⟨P, hP, hPrep⟩ := aggregatePubkeyPoint_skToPk sks hne
  simp only [fastAggregateVerify, hP]
  rw [pointToPubkey_eq_of_represents hPrep]

/-- Honest signatures on one message aggregate to a point of the key sum times the hash.

The hash of the message represents `b • g2`, and there must be at least one key. -/
private theorem aggregate_map_mul {Q : G2} {b : Fr} (hb : G2.Represents Q b)
    (keys : List SecretKey) (nonempty : keys ≠ []) :
    ∃ S, aggregate (keys.map fun sk => pointToSignature (G2.mul Q sk.val)).toArray =
        .ok (pointToSignature S) ∧ G2.Represents S ((keys.map (·.val)).sum * b) := by
  obtain ⟨S, hS, hSrep⟩ := foldlM_aggregate _ _ (fun sk : SecretKey => hb.mul sk.val) keys
    G2.represents_zero
  refine ⟨S, ?_, (sum_map_mul keys (·.val) b) ▸ hSrep⟩
  unfold aggregate
  rw [ite_eq_right (by cases keys with
    | nil => exact absurd rfl nonempty
    | cons _ _ => exact Bool.false_ne_true)]
  simp only [List.foldlM_toArray]
  rw [hS]
  rfl

/-- Honest signatures on one message aggregate to a signature that verifies under the key sum.

The secret keys must not sum to zero.

If they sum to zero, the aggregate key is the point at infinity, which key validation rejects. -/
theorem fastAggregateVerify_aggregate (sks : List SecretKey) (hne : sks ≠ [])
    (hsum : (sks.map (·.val)).sum ≠ 0) (msg : ByteArray) :
    ∃ sigs, sks.mapM (fun sk => sign sk msg) = .ok sigs ∧
      ∃ sig, aggregate sigs.toArray = .ok sig ∧
        fastAggregateVerify (sks.map skToPk).toArray msg sig = true := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup msg DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  obtain ⟨S, hS, hSrep⟩ := aggregate_map_mul hb sks hne
  -- The sum of the signatures is the sum of the keys times the discrete logarithm of the hash.
  exact ⟨_, mapM_sign hQ sks, pointToSignature S, hS,
    fastAggregateVerify_of_represents hne hsum hQ hb hSrep⟩

/-- An aggregate of signatures on one message verifies under their signing keys.

The keys must be nonempty and have a nonzero scalar sum. -/
theorem fastAggregateVerify_aggregate_of_forall₂ {keys : List SecretKey}
    {signatures : List BLSSignature} {message : ByteArray} {signature : BLSSignature}
    (signed : List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures)
    (nonempty : keys ≠ []) (sum : (keys.map (·.val)).sum ≠ 0)
    (aggregated : aggregate signatures.toArray = .ok signature) :
    fastAggregateVerify (keys.map skToPk).toArray message signature = true := by
  obtain ⟨signatures', signs, signature', built, verifies⟩ :=
    fastAggregateVerify_aggregate keys nonempty sum message
  have sameSignatures : signatures' = signatures :=
    Except.ok.inj (signs.symm.trans (List.mapM_eq_ok_iff_forall₂.mpr signed))
  subst signatures'
  have sameAggregate : signature' = signature :=
    Except.ok.inj (built.symm.trans aggregated)
  simpa only [sameAggregate] using verifies

/-- An aggregate of honest signatures on one message represents the key sum times the hash.

The hash of the message represents `b • g2`. -/
private theorem aggregate_group {message : ByteArray} {Q : G2} {b : Fr}
    (hQ : HashToCurve.hashToG2 message DST = .ok Q) (hb : G2.Represents Q b)
    {keys : List SecretKey} {signatures : List BLSSignature} {joint : BLSSignature}
    (signed : List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures)
    (aggregated : aggregate signatures.toArray = .ok joint) :
    ∃ R, joint = pointToSignature R ∧ G2.Represents R ((keys.map (·.val)).sum * b) := by
  have signs := (List.mapM_eq_ok_iff_forall₂.mpr signed).symm.trans (mapM_sign hQ keys)
  rw [Except.ok.injEq] at signs
  subst signs
  -- With no key, the aggregation fails.
  have nonempty : keys ≠ [] := by
    rintro rfl
    exact absurd aggregated (by simp [aggregate])
  obtain ⟨S, hS, hSrep⟩ := aggregate_map_mul hb keys nonempty
  exact ⟨S, Except.ok.inj (aggregated.symm.trans hS), hSrep⟩

/-- Folding aggregates of honest groups into an accumulator represents the running key sum. -/
private theorem foldlM_groups
    -- A message, its hash `Q` and a scalar `b`.
    {message : ByteArray} {Q : G2} {b : Fr}
    -- The message hashes to `Q`.
    (hQ : HashToCurve.hashToG2 message DST = .ok Q)
    -- The hash of the message represents `b • g2`.
    (hb : G2.Represents Q b)
    -- Groups of secret keys, and one aggregate signature per group.
    {groups : List (List SecretKey)} {aggregates : List BLSSignature}
    -- Each group signs the message, and its signatures aggregate into the matching aggregate.
    (joined : List.Forall₂ (fun keys joint => ∃ signatures,
      List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures ∧
        aggregate signatures.toArray = .ok joint) groups aggregates)
    -- The accumulator represents `a`.
    {acc : G2} {a : Fr} (hacc : G2.Represents acc a) :
    -- Decoding each aggregate and adding it to the accumulator succeeds with a point `R`.
    ∃ R, aggregates.foldlM
        (fun agg sig => do
          let p ← G2.uncompress sig
          pure (G2.add agg p)) acc = .ok R ∧
      -- The point `R` represents `a` plus the sum of all the keys times `b`.
      G2.Represents R (a + (groups.flatten.map (·.val)).sum * b) := by
  have decoded : List.Forall₂ (fun keys signature => ∃ R, G2.uncompress signature = .ok R ∧
      G2.Represents R ((keys.map (·.val)).sum * b)) groups aggregates :=
    joined.imp fun _ _ ⟨_, signed, aggregated⟩ => by
      obtain ⟨S, rfl, hSrep⟩ := aggregate_group hQ hb signed aggregated
      obtain ⟨r, hr, -, hrep⟩ := G2.uncompress_compress_of_represents hSrep
      exact ⟨r, hr, hrep⟩
  obtain ⟨R, hR, hRrep⟩ := foldlM_uncompress_add _ decoded hacc
  rw [List.sum_map_mul_right, sum_map_sum_flatten] at hRrep
  exact ⟨R, hR, hRrep⟩

/-- Honest signatures on one message aggregate, whatever their keys sum to.

There must be at least one key. -/
theorem aggregate_sign_exists_ok {keys : List SecretKey} {signatures : List BLSSignature}
    {message : ByteArray}
    (signed : List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures)
    (nonempty : keys ≠ []) : ∃ signature, aggregate signatures.toArray = .ok signature := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  -- Rewrite the signatures as multiples of the hash, so the kernel never evaluates a point.
  have signs := (List.mapM_eq_ok_iff_forall₂.mpr signed).symm.trans (mapM_sign hQ keys)
  rw [Except.ok.injEq] at signs
  subst signs
  obtain ⟨S, hS, -⟩ := aggregate_map_mul hb keys nonempty
  exact ⟨_, hS⟩

/-- Aggregates of honest signatures on one message aggregate to a point of the key sum. -/
private theorem aggregate_groups
    -- A message, its hash `Q` and a scalar `b`.
    {message : ByteArray} {Q : G2} {b : Fr}
    -- The message hashes to `Q`.
    (hQ : HashToCurve.hashToG2 message DST = .ok Q)
    -- The hash of the message represents `b • g2`.
    (hb : G2.Represents Q b)
    -- Groups of secret keys, and one aggregate signature per group.
    {groups : List (List SecretKey)} {aggregates : List BLSSignature}
    -- Each group signs the message, and its signatures aggregate into the matching aggregate.
    (joined : List.Forall₂ (fun keys joint => ∃ signatures,
      List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures ∧
        aggregate signatures.toArray = .ok joint) groups aggregates)
    -- There is at least one group.
    (nonempty : groups ≠ []) :
    -- Aggregating the aggregates succeeds with the signature of a point `R`.
    ∃ R, aggregate aggregates.toArray = .ok (pointToSignature R) ∧
      -- The point `R` represents the sum of all the keys times `b`.
      G2.Represents R ((groups.flatten.map (·.val)).sum * b) := by
  obtain ⟨R, hR, hRrep⟩ := foldlM_groups hQ hb joined G2.represents_zero
  refine ⟨R, ?_, (zero_add ((groups.flatten.map (·.val)).sum * b)) ▸ hRrep⟩
  unfold aggregate
  rw [ite_eq_right (by cases joined with
    | nil => exact absurd rfl nonempty
    | cons _ _ => exact Bool.false_ne_true)]
  simp only [List.foldlM_toArray]
  rw [hR]
  rfl

/-- Aggregates of honest signatures on one message aggregate again.

There must be at least one group. -/
theorem aggregate_of_groups_exists_ok {groups : List (List SecretKey)}
    {aggregates : List BLSSignature} {message : ByteArray}
    (joined : List.Forall₂ (fun keys joint => ∃ signatures,
      List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures ∧
        aggregate signatures.toArray = .ok joint) groups aggregates)
    (nonempty : groups ≠ []) :
    ∃ signature, aggregate aggregates.toArray = .ok signature := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  obtain ⟨R, hR, -⟩ := aggregate_groups hQ hb joined nonempty
  exact ⟨_, hR⟩

/-- An aggregate of aggregates of signatures on one message verifies under all their keys. -/
theorem fastAggregateVerify_aggregate_of_groups
    -- Groups of secret keys, one aggregate per group, a message and a signature.
    {groups : List (List SecretKey)}
    {aggregates : List BLSSignature} {message : ByteArray} {signature : BLSSignature}
    -- Each group signs the message, and its signatures aggregate into the matching aggregate.
    (joined : List.Forall₂ (fun keys joint => ∃ signatures,
      List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures ∧
        aggregate signatures.toArray = .ok joint) groups aggregates)
    -- There is at least one key.
    (nonempty : groups.flatten ≠ [])
    -- The keys of all groups do not sum to zero.
    (sum : (groups.flatten.map (·.val)).sum ≠ 0)
    -- The aggregates aggregate into `signature`.
    (aggregated : aggregate aggregates.toArray = .ok signature) :
    -- The fast aggregate verification accepts `signature` on the message under all public keys.
    fastAggregateVerify (groups.flatten.map skToPk).toArray message signature = true := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  -- With no group, there is no key.
  have someGroup : groups ≠ [] := by
    rintro rfl
    exact nonempty rfl
  obtain ⟨R, hR, hRrep⟩ := aggregate_groups hQ hb joined someGroup
  -- The given signature is the computed aggregate.
  obtain rfl := Except.ok.inj (aggregated.symm.trans hR)
  exact fastAggregateVerify_of_represents nonempty sum hQ hb hRrep

/-- An honest signature passes the fast aggregate verification under its one public key. -/
theorem fastAggregateVerify_sign (sk : SecretKey) (msg : ByteArray)
    {sig : BLSSignature} (signed : sign sk msg = .ok sig) :
    fastAggregateVerify #[skToPk sk] msg sig = true := by
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup msg DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  unfold sign at signed
  rw [coreSign_eq hQ sk, Except.ok.injEq] at signed
  subst signed
  have verifies := fastAggregateVerify_of_represents (sks := [sk]) (List.cons_ne_nil _ _)
    (by simpa using sk.property) hQ hb (by simpa using hb.mul sk.val)
  exact verifies

/-! ## Aggregation on several messages -/

/-- The hash of a message under the message tag. -/
private noncomputable def hashPoint (msg : ByteArray) : G2 :=
  Classical.choose (HashToCurve.hashToG2_total_inSubgroup msg DST DST_size_ne_zero)

private theorem hashPoint_spec (msg : ByteArray) :
    HashToCurve.hashToG2 msg DST = .ok (hashPoint msg) ∧ G2.Valid (hashPoint msg) ∧
      G2.inSubgroup (hashPoint msg) = true :=
  Classical.choose_spec (HashToCurve.hashToG2_total_inSubgroup msg DST DST_size_ne_zero)

/-- The discrete logarithm of the hash of a message, which exists but is never computed. -/
private noncomputable def hashScalar (msg : ByteArray) : Fr :=
  Classical.choose ((G2.inSubgroup_iff_exists_represents (hashPoint_spec msg).2.1).mp
    (hashPoint_spec msg).2.2)

private theorem hashScalar_spec (msg : ByteArray) :
    G2.Represents (hashPoint msg) (hashScalar msg) :=
  Classical.choose_spec ((G2.inSubgroup_iff_exists_represents (hashPoint_spec msg).2.1).mp
    (hashPoint_spec msg).2.2)

/-- The point that key validation returns for the public key of a secret key. -/
private noncomputable def keyPoint (sk : SecretKey) : G1 :=
  Classical.choose (G1.keyValidatePoint_compress_mul sk.property)

private theorem keyPoint_spec (sk : SecretKey) :
    G1.keyValidatePoint (skToPk sk).bytes = .ok (keyPoint sk) ∧
      G1.Represents (keyPoint sk) sk.val :=
  Classical.choose_spec (G1.keyValidatePoint_compress_mul sk.property)

/-- Signing each pair of a key and a message succeeds with the multiple of its hash. -/
private theorem mapM_sign_pairs (l : List (SecretKey × ByteArray)) :
    l.mapM (fun p => sign p.1 p.2) =
      .ok (l.map fun p => pointToSignature (G2.mul (hashPoint p.2) p.1.val)) :=
  EthLib.Base.mapM_eq_ok_map fun p _ => sign_eq (hashPoint_spec p.2).1 p.1

/-- The pair that the aggregate verification builds from a valid key and a hashed message.

It is stated on a variable key, so the kernel never evaluates a key to check its length. -/
private theorem keyMessagePair_of_valid {k : Vector UInt8 48} {msg : ByteArray} {P : G1}
    {Q : G2} (hk : G1.keyValidatePoint k = .ok P) (hq : HashToCurve.hashToG2 msg DST = .ok Q) :
    keyMessagePair DST (bytesOfVector k, msg) = .ok (G1.neg P, Q) := by
  unfold keyMessagePair
  rw [exactBytes?_bytesOfVector]
  dsimp only
  rw [hk, hq]
  rfl

/-- The pairs that the aggregate verification builds from honest keys and messages.

The key of each pair is any public key that key validation reads as the key point of its secret key.

It stays a variable, so the kernel never evaluates a key to check its length. -/
private theorem mapM_pairs (keyOf : SecretKey × ByteArray → BLSPubkey)
    (hkey : ∀ p, G1.keyValidatePoint (keyOf p).bytes = .ok (keyPoint p.1))
    (l : List (SecretKey × ByteArray)) :
    (l.map fun p => (bytesOfVector (keyOf p).bytes, p.2)).mapM (keyMessagePair DST) =
      .ok (l.map fun p => (G1.neg (keyPoint p.1), hashPoint p.2)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mapM_cons]
    rw [keyMessagePair_of_valid (hkey p) (hashPoint_spec p.2).1, ih]
    rfl

/-- The scalars of an aggregate verification cancel. -/
private theorem aggregate_scalars {α : Type} (l : List α) (f g : α → Fr) :
    (List.zipWith (· * ·) (1 :: l.map fun x => -f x)
      ((0 + (l.map fun x => f x * g x).sum) :: l.map g)).sum = 0 := by
  rw [List.zipWith_cons_cons, List.sum_cons, List.zipWith_map, List.zipWith_self, zero_add,
    one_mul]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

/-- Honest signatures on several messages aggregate to a signature that verifies.

The messages need not differ, as the proof-of-possession scheme allows. -/
theorem aggregateVerify_aggregate (l : List (SecretKey × ByteArray))
    (hne : l ≠ []) :
    ∃ sigs, l.mapM (fun p => sign p.1 p.2) = .ok sigs ∧
      ∃ sig, aggregate sigs.toArray = .ok sig ∧
        aggregateVerify (l.map (skToPk ·.1)).toArray (l.map (·.2)).toArray sig = true := by
  have hpt : ∀ p : SecretKey × ByteArray,
      G2.Represents (G2.mul (hashPoint p.2) p.1.val) (p.1.val * hashScalar p.2) :=
    fun p => (hashScalar_spec p.2).mul p.1.val
  obtain ⟨S, hS, hSrep⟩ := foldlM_aggregate _ _ hpt l G2.represents_zero
  refine ⟨_, mapM_sign_pairs l, pointToSignature S, ?_, ?_⟩
  · unfold aggregate
    rw [ite_eq_right (by cases l with
      | nil => exact absurd rfl hne
      | cons _ _ => exact Bool.false_ne_true)]
    simp only [List.foldlM_toArray]
    rw [hS]
    rfl
  · obtain ⟨r, hr, hsub, hrep⟩ := G2.uncompress_compress_of_represents hSrep
    unfold aggregateVerify coreAggregateVerify
    rw [ite_eq_right (by cases l with
      | nil => exact absurd rfl hne
      | cons _ _ => simp)]
    rw [pointToSignature_eq S, exactBytes?_bytesOfVector]
    dsimp only
    rw [hr]
    dsimp only
    -- Name the keys, so the kernel never evaluates one to check its length.
    have hkey : ∀ p : SecretKey × ByteArray,
        G1.keyValidatePoint ((fun x : SecretKey × ByteArray => skToPk x.1) p).bytes =
          .ok (keyPoint p.1) :=
      fun p => (keyPoint_spec p.1).1
    generalize (fun x : SecretKey × ByteArray => skToPk x.1) = keyOf at hkey ⊢
    rw [show signatureSubgroupCheck r = true from hsub, Bool.true_and, List.map_toArray,
      List.map_map, List.zip_toArray, List.zip_map', List.mapM_toArray]
    simp only [Function.comp_apply]
    rw [mapM_pairs keyOf hkey]
    dsimp only [Functor.map, Except.map]
    -- One pair for the signature, then one for each key and message.
    have hpairs : #[(G1.generator, r)] ++
        (l.map fun p => (G1.neg (keyPoint p.1), hashPoint p.2)).toArray =
        ((G1.generator, r) :: l.map fun p => (G1.neg (keyPoint p.1), hashPoint p.2)).toArray := by
      simp
    rw [hpairs]
    refine (pairingLaws.pairingCheck_iff
      ((G1.generator, r) :: l.map fun p => (G1.neg (keyPoint p.1), hashPoint p.2))
      (1 :: l.map fun p => -p.1.val)
      ((0 + (l.map fun p => p.1.val * hashScalar p.2).sum) :: l.map fun p => hashScalar p.2)
      (by rw [List.length_cons, List.length_map, List.length_cons, List.length_map])
      (by rw [List.length_cons, List.length_map, List.length_cons, List.length_map]) ?_).mpr ?_
    · intro i hi
      cases i with
      | zero => exact ⟨G1.represents_generator, hrep⟩
      | succ i =>
        simp only [List.length_cons, List.length_map, Nat.add_lt_add_iff_right] at hi
        simp only [List.getElem_cons_succ, List.getElem_map]
        exact ⟨(keyPoint_spec _).2.neg, hashScalar_spec _⟩
    · exact aggregate_scalars l (fun p => p.1.val) (fun p => hashScalar p.2)


/-! ## The Ethereum wrapper -/

/-- The Ethereum key aggregation of honest public keys is the key of their scalar sum.

The list must be nonempty, but its scalar sum may be zero. -/
theorem ethAggregatePubkeys_skToPk (sks : List SecretKey) (hne : sks ≠ []) :
    ethAggregatePubkeys (sks.map skToPk).toArray =
      .ok (pointToPubkey (G1.mul G1.generator (sks.map (·.val)).sum)) := by
  obtain ⟨P, hP, hPrep⟩ := aggregatePubkeyPoint_skToPk sks hne
  unfold ethAggregatePubkeys
  rw [hP, bind_ok_pure, pointToPubkey_eq_of_represents hPrep]

/-- A successful Ethereum key aggregation is the key of a point that represents the scalar sum.

That point is the sum of the keys, as the fast aggregate verification computes it. -/
theorem ethAggregatePubkeys_represents {keys : Array BLSPubkey} {aggregate : BLSPubkey}
    (ok : ethAggregatePubkeys keys = .ok aggregate) :
    ∃ P, aggregatePubkeyPoint keys = .ok P ∧ aggregate = pointToPubkey P ∧
      G1.Represents P (keys.toList.map keyScalar).sum := by
  simp only [ethAggregatePubkeys, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨P, summed, rfl⟩ := ok
  exact ⟨P, summed, rfl, represents_of_aggregatePubkeyPoint (by simpa using summed)⟩

/-- With no keys, the Ethereum fast aggregate verification accepts only the point at infinity. -/
theorem ethFastAggregateVerify_empty (msg : ByteArray) (sig : BLSSignature) :
    ethFastAggregateVerify #[] msg sig = true ↔ sig = G2_POINT_AT_INFINITY := by
  simp [ethFastAggregateVerify]

/-- The signature of the point at infinity is the constant of the Ethereum wrapper. -/
theorem pointToSignature_zero : pointToSignature G2.zero = G2_POINT_AT_INFINITY := by
  simp [pointToSignature, G2_POINT_AT_INFINITY]

/-- Honest signatures on one message pass the Ethereum fast aggregate verification.

The secret keys must not sum to zero. -/
theorem ethFastAggregateVerify_aggregate (sks : List SecretKey)
    (hne : sks ≠ []) (hsum : (sks.map (·.val)).sum ≠ 0) (msg : ByteArray) :
    ∃ sigs, sks.mapM (fun sk => sign sk msg) = .ok sigs ∧
      ∃ sig, aggregate sigs.toArray = .ok sig ∧
        ethFastAggregateVerify (sks.map skToPk).toArray msg sig = true := by
  obtain ⟨sigs, hsigs, sig, hagg, hv⟩ := fastAggregateVerify_aggregate sks hne hsum msg
  refine ⟨sigs, hsigs, sig, hagg, ?_⟩
  unfold ethFastAggregateVerify
  rw [ite_eq_right (by cases sks with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Bool.false_ne_true)]
  exact hv

/-! ## Aggregates at the point at infinity -/

/-- The signatures of a message by some keys do not aggregate to the point at infinity.

It holds for no keys, where the aggregation fails. -/
def Apart (keys : List SecretKey) (message : ByteArray) : Prop :=
  ∀ signatures : List BLSSignature,
    List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures →
      aggregate signatures.toArray ≠ .ok G2_POINT_AT_INFINITY

/-- Two representatives of one multiple of the generator have the same signature. -/
private theorem pointToSignature_congr {R S : G2} {a : Fr} (hR : G2.Represents R a)
    (hS : G2.Represents S a) : pointToSignature R = pointToSignature S :=
  G2.compress_congr hR.1 hS.1 (hR.2.trans hS.2.symm)

/-- Keys whose signatures of a message do not aggregate to the point at infinity sum to nonzero.

There must be at least one key. -/
theorem sum_ne_zero_of_apart {keys : List SecretKey} {message : ByteArray}
    (nonempty : keys ≠ []) (apart : Apart keys message) : (keys.map (·.val)).sum ≠ 0 := by
  intro zero
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  obtain ⟨S, hS, hSrep⟩ := aggregate_map_mul hb keys nonempty
  rw [zero, zero_mul] at hSrep
  -- With a zero sum, the aggregate represents zero, so it is the point at infinity.
  refine apart _ (List.mapM_eq_ok_iff_forall₂.mp (mapM_sign hQ keys)) ?_
  rw [hS, pointToSignature_congr hSrep G2.represents_zero, pointToSignature_eq, G2.compress_zero]
  rfl

/-- Aggregates of the signatures of one message by groups of keys aggregate as all those do.

So their aggregate is not the point at infinity when that of all the signatures is not. -/
theorem aggregate_of_groups_ne_infinity {groups : List (List SecretKey)}
    {aggregates : List BLSSignature} {message : ByteArray}
    (joined : List.Forall₂ (fun keys joint => ∃ signatures,
      List.Forall₂ (fun key sig => sign key message = .ok sig) keys signatures ∧
        aggregate signatures.toArray = .ok joint) groups aggregates)
    (apart : Apart groups.flatten message) :
    aggregate aggregates.toArray ≠ .ok G2_POINT_AT_INFINITY := by
  -- With no group there is no aggregate, and the aggregation fails.
  by_cases empty : groups = []
  · subst empty
    obtain rfl := List.forall₂_nil_left_iff.mp joined
    simp [aggregate]
  have nonempty : groups ≠ [] := empty
  obtain ⟨Q, hQ, hv, hs⟩ := HashToCurve.hashToG2_total_inSubgroup message DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hv).mp hs
  obtain ⟨R, hR, hRrep⟩ := aggregate_groups hQ hb joined nonempty
  -- The first group has an aggregate, so it holds a key.
  have flatNonempty : groups.flatten ≠ [] := by
    cases joined with
    | nil => exact absurd rfl nonempty
    | cons head _ =>
      obtain ⟨signatures, signed, aggregated⟩ := head
      intro empty
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp (List.flatten_cons ▸ empty)
      obtain rfl := List.forall₂_nil_left_iff.mp signed
      exact absurd aggregated (by simp [aggregate])
  -- Both aggregates represent the sum of all the keys times the hash.
  obtain ⟨S, hS, hSrep⟩ := aggregate_map_mul hb groups.flatten flatNonempty
  rw [hR, pointToSignature_congr hRrep hSrep, ← hS]
  exact apart _ (List.mapM_eq_ok_iff_forall₂.mp (mapM_sign hQ _))

end Signatures

end EthLib.Cryptography.Bls
