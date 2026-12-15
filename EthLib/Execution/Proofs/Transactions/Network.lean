module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Execution.Transactions.Network

/-!
# Proofs: the network form of blob transactions

These proofs cover the bytes of the network form, the check of its blobs and its error codes.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Kzg
open EthLib.Serialization.Rlp

/-! ## Bytes -/

/-- A KZG commitment keeps the laws of the RLP string of its 48 bytes. -/
instance : LawfulCodec KZGCommitment :=
  .wrapper KZGCommitment.mk KZGCommitment.bytes (fun _ => rfl) (fun _ => rfl)

/-- A KZG proof keeps the laws of the RLP string of its 48 bytes. -/
instance : LawfulCodec KZGProof :=
  .wrapper KZGProof.mk KZGProof.bytes (fun _ => rfl) (fun _ => rfl)

/-- A type with a network form is the type 3 from Dencun, or the type 6 from Hegotá. -/
theorem hasNetworkForm_iff (fork : Fork) (type : UInt8) :
    hasNetworkForm fork type = true ↔
      (type = 3 ∧ .dencun ≤ fork) ∨ (type = FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork) := by
  unfold hasNetworkForm
  by_cases h3 : type = 3
  · subst h3
    simp [typeFork, FrameTransactions.FRAME_TX_TYPE]
  · by_cases h6 : type = FrameTransactions.FRAME_TX_TYPE
    · subst h6
      simp [typeFork, FrameTransactions.FRAME_TX_TYPE]
    · simp [h3, h6]

/-- The form check of a block passes on a frame transaction at each fork that has its form. -/
theorem checkFrameForm_of_fork_le {fork : Fork} {tx : FrameTransactions.FrameTransaction}
    (h : tx.fork ≤ fork) : checkFrameForm fork tx = .ok () :=
  (checkFrameForm_eq_ok_iff (Nat.le_trans (hegota_le_frameFork tx) h)).mpr h

/-- A transaction with blobs has a network form at each fork that has the transaction. -/
theorem BlobCarrier.hasNetworkForm_of_fork_le {fork : Fork} {c : BlobCarrier}
    (h : c.toTransaction.typeAddedAt ≤ fork) : hasNetworkForm fork c.type = true := by
  rw [hasNetworkForm_iff]
  cases c with
  | blob tx => exact .inl ⟨rfl, h⟩
  | frame tx => exact .inr ⟨rfl, Nat.le_trans (hegota_le_frameFork tx) h⟩

/-- The payload body of a transaction with blobs reads back from its RLP list, under its type.

That holds at each fork that has the transaction. -/
theorem BlobCarrier.ofItem_toItem {fork : Fork} {c : BlobCarrier}
    (hFork : c.toTransaction.typeAddedAt ≤ fork) :
    BlobCarrier.ofItem fork c.type c.toItem = .ok c := by
  cases c with
  | blob tx =>
    simp [BlobCarrier.ofItem, BlobCarrier.type, BlobCarrier.toItem, LawfulCodec.ofItem_toItem,
      Except.mapError, Functor.map, Except.map]
  | frame tx =>
    have hc : checkFrameForm fork tx = .ok () := checkFrameForm_of_fork_le hFork
    simp [BlobCarrier.ofItem, BlobCarrier.type, BlobCarrier.toItem, FrameTransactions.FRAME_TX_TYPE,
      FrameTransactions.FrameTransaction.ofItem_toItem, hc, Except.mapError, Functor.map,
      Except.map, bind, Except.bind, pure, Except.pure]

/-- A list that holds a payload body under a type is the list of that body, of that type. -/
theorem BlobCarrier.toItem_of_ofItem {fork : Fork} {type : UInt8} {item : Item} {c : BlobCarrier}
    (h : BlobCarrier.ofItem fork type item = .ok c) : c.toItem = item ∧ c.type = type := by
  unfold BlobCarrier.ofItem at h
  split at h
  · rename_i h3
    obtain ⟨tx, htx, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
    exact ⟨LawfulCodec.toItem_of_ofItem htx, h3.symm⟩
  split at h
  · rename_i h6
    obtain ⟨tx, htx, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
    obtain ⟨tx', hd, htx⟩ := bind_ok_iff.mp htx
    obtain ⟨u, -, htx⟩ := bind_ok_iff.mp htx
    cases htx
    exact ⟨FrameTransactions.FrameTransaction.toItem_of_ofItem hd, h6.symm⟩
  · exact nomatch h

/-- A frame transaction that a payload body reads to passes the form check of a block. -/
theorem BlobCarrier.checkFrameForm_of_ofItem {fork : Fork} {type : UInt8} {item : Item}
    {tx : FrameTransactions.FrameTransaction}
    (h : BlobCarrier.ofItem fork type item = .ok (.frame tx)) :
    checkFrameForm fork tx = .ok () := by
  unfold BlobCarrier.ofItem at h
  split at h
  · obtain ⟨tx', -, h⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
    cases h
  split at h
  · obtain ⟨tx', htx, h⟩ := map_ok_iff.mp (mapError_ok_iff.mp h)
    cases h
    obtain ⟨tx'', -, htx⟩ := bind_ok_iff.mp htx
    obtain ⟨u, hc, htx⟩ := bind_ok_iff.mp htx
    cases htx
    exact hc
  · exact nomatch h

/-- The sidecar of a network form reads back from its three RLP items. -/
theorem NetworkBlobTransaction.sidecarOfItems_toItem (blobs : List Blob)
    (commitments : List KZGCommitment) (proofs : List KZGProof) :
    NetworkBlobTransaction.sidecarOfItems (Codec.toItem blobs) (Codec.toItem commitments)
      (Codec.toItem proofs) = .ok (blobs, commitments, proofs) := by
  simp [NetworkBlobTransaction.sidecarOfItems, LawfulCodec.ofItem_toItem, Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- Three RLP items that hold a sidecar are the items of that sidecar. -/
theorem NetworkBlobTransaction.toItem_of_sidecarOfItems {b c p : Item} {blobs : List Blob}
    {commitments : List KZGCommitment} {proofs : List KZGProof}
    (h : NetworkBlobTransaction.sidecarOfItems b c p = .ok (blobs, commitments, proofs)) :
    Codec.toItem blobs = b ∧ Codec.toItem commitments = c ∧ Codec.toItem proofs = p := by
  have h := mapError_ok_iff.mp h
  obtain ⟨x1, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨x2, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨x3, h3, h⟩ := bind_ok_iff.mp h
  cases h
  exact ⟨LawfulCodec.toItem_of_ofItem h1, LawfulCodec.toItem_of_ofItem h2,
    LawfulCodec.toItem_of_ofItem h3⟩

/-- The network form reads back from its RLP list under its type.

That holds at each fork that has its transaction. -/
theorem NetworkBlobTransaction.ofItem_toItem {fork : Fork} {w : NetworkBlobTransaction}
    (hFork : w.tx.toTransaction.typeAddedAt ≤ fork) :
    NetworkBlobTransaction.ofItem fork w.tx.type (w.toItem fork) = .ok w := by
  unfold NetworkBlobTransaction.ofItem NetworkBlobTransaction.toItem
  by_cases h : fork ≥ .fusaka
  · simp [h, LawfulCodec.ofItem_toItem, WRAPPER_VERSION, BlobCarrier.ofItem_toItem hFork,
      sidecarOfItems_toItem, Except.mapError, bind, Except.bind, pure, Except.pure]
  · simp [h, BlobCarrier.ofItem_toItem hFork, sidecarOfItems_toItem, Except.mapError, bind,
      Except.bind, pure, Except.pure]

/-- A list that holds a network form under a type is the list of that form, of that type. -/
theorem NetworkBlobTransaction.toItem_of_ofItem {fork : Fork} {type : UInt8} {item : Item}
    {w : NetworkBlobTransaction} (h : NetworkBlobTransaction.ofItem fork type item = .ok w) :
    w.toItem fork = item ∧ w.tx.type = type := by
  unfold NetworkBlobTransaction.ofItem at h
  unfold NetworkBlobTransaction.toItem
  split at h
  · rename_i hf
    split at h
    · rename_i tx v b c p
      obtain ⟨version, hv, h⟩ := bind_ok_iff.mp h
      have hv := LawfulCodec.toItem_of_ofItem (mapError_ok_iff.mp hv)
      split at h
      · exact nomatch h
      rename_i hver
      simp only [ne_eq, Decidable.not_not] at hver
      subst hver
      obtain ⟨carrier, hc, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨blobs, commitments, proofs⟩, hs, h⟩ := bind_ok_iff.mp h
      cases h
      obtain ⟨hct, hty⟩ := BlobCarrier.toItem_of_ofItem (mapError_ok_iff.mp hc)
      obtain ⟨hb, hcm, hp⟩ := toItem_of_sidecarOfItems hs
      simp only [hf, ↓reduceIte, hv, hct, hb, hcm, hp, hty, and_self]
    · exact nomatch h
    · exact nomatch h
  · rename_i hf
    split at h
    · obtain ⟨carrier, hc, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨blobs, commitments, proofs⟩, hs, h⟩ := bind_ok_iff.mp h
      cases h
      obtain ⟨hct, hty⟩ := BlobCarrier.toItem_of_ofItem (mapError_ok_iff.mp hc)
      obtain ⟨hb, hcm, hp⟩ := toItem_of_sidecarOfItems hs
      simp only [hf, ↓reduceIte, hct, hb, hcm, hp, hty, and_self]
    · exact nomatch h
    · exact nomatch h

/-- A frame transaction that a network form reads to passes the form check of a block. -/
theorem NetworkBlobTransaction.checkFrameForm_of_ofItem {fork : Fork} {type : UInt8} {item : Item}
    {w : NetworkBlobTransaction} {tx : FrameTransactions.FrameTransaction}
    (h : NetworkBlobTransaction.ofItem fork type item = .ok w) (hw : w.tx = .frame tx) :
    checkFrameForm fork tx = .ok () := by
  unfold NetworkBlobTransaction.ofItem at h
  split at h
  · split at h
    · obtain ⟨version, -, h⟩ := bind_ok_iff.mp h
      split at h
      · exact nomatch h
      obtain ⟨carrier, hc, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨blobs, commitments, proofs⟩, -, h⟩ := bind_ok_iff.mp h
      cases h
      subst hw
      exact BlobCarrier.checkFrameForm_of_ofItem (mapError_ok_iff.mp hc)
    · exact nomatch h
    · exact nomatch h
  · split at h
    · obtain ⟨carrier, hc, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨blobs, commitments, proofs⟩, -, h⟩ := bind_ok_iff.mp h
      cases h
      subst hw
      exact BlobCarrier.checkFrameForm_of_ofItem (mapError_ok_iff.mp hc)
    · exact nomatch h
    · exact nomatch h

/-- The network form reads back from its bytes, at each fork that has its transaction. -/
theorem decodeNetwork_encodeNetwork {fork : Fork} {w : NetworkBlobTransaction} {bytes : ByteArray}
    (hFork : w.tx.toTransaction.typeAddedAt ≤ fork) (h : encodeNetwork fork w = .ok bytes) :
    decodeNetwork fork bytes = .ok w := by
  simp only [encodeNetwork, Functor.map, Except.map] at h
  split at h
  · exact nomatch h
  rename_i payload hPayload
  cases h
  have hList : (typedBytes w.tx.type payload).data.toList = w.tx.type :: payload.data.toList := by
    simp [typedBytes]
  unfold decodeNetwork
  rw [hList]
  simp only [BlobCarrier.hasNetworkForm_of_fork_le hFork, ↓reduceIte, Array.toArray_toList]
  rw [show (⟨payload.data⟩ : ByteArray) = payload from rfl,
    Serialization.Rlp.decode_encode _ _ hPayload]
  exact NetworkBlobTransaction.ofItem_toItem hFork

/-- Bytes that decode to a network form are the encoding of that form.

So at one fork, two different byte strings never decode to the same network form. -/
theorem encodeNetwork_of_decodeNetwork {fork : Fork} {bytes : ByteArray}
    {w : NetworkBlobTransaction} (h : decodeNetwork fork bytes = .ok w) :
    encodeNetwork fork w = .ok bytes := by
  unfold decodeNetwork at h
  split at h
  · exact nomatch h
  rename_i type payload hbytes
  split at h
  · obtain ⟨item, hitem, h⟩ := bind_ok_iff.mp h
    have hitem := mapError_ok_iff.mp hitem
    obtain ⟨hw, hType⟩ := NetworkBlobTransaction.toItem_of_ofItem h
    simp only [encodeNetwork, hw, hType, Serialization.Rlp.encode_decode _ _ hitem, Functor.map,
      Except.map, Except.ok.injEq]
    apply ByteArray.ext
    rw [← Array.toList_inj, hbytes]
    simp [typedBytes]
  · exact nomatch h

/-- Bytes that decode to a network form are at a fork where its type has one. -/
theorem hasNetworkForm_of_decodeNetwork {fork : Fork} {bytes : ByteArray}
    {w : NetworkBlobTransaction} (h : decodeNetwork fork bytes = .ok w) :
    hasNetworkForm fork w.tx.type = true := by
  unfold decodeNetwork at h
  split at h
  · exact nomatch h
  split at h
  · rename_i hc
    obtain ⟨item, -, h⟩ := bind_ok_iff.mp h
    rw [(NetworkBlobTransaction.toItem_of_ofItem h).2]
    exact hc
  · exact nomatch h

/-- Bytes that decode to a network form are at a fork that has its transaction. -/
theorem fork_le_of_decodeNetwork {fork : Fork} {bytes : ByteArray}
    {w : NetworkBlobTransaction} (h : decodeNetwork fork bytes = .ok w) :
    w.tx.toTransaction.typeAddedAt ≤ fork := by
  have hn := hasNetworkForm_of_decodeNetwork h
  rw [hasNetworkForm_iff] at hn
  cases hw : w.tx with
  | blob tx =>
    rw [hw] at hn
    rcases hn with ⟨-, hd⟩ | ⟨h6, -⟩
    · exact hd
    · simp [BlobCarrier.type, FrameTransactions.FRAME_TX_TYPE] at h6
  | frame tx =>
    rw [hw] at hn
    rcases hn with ⟨h3, -⟩ | ⟨-, hh⟩
    · simp [BlobCarrier.type, FrameTransactions.FRAME_TX_TYPE] at h3
    · -- The decoder ran the form check of a block on the frame transaction.
      unfold decodeNetwork at h
      split at h
      · exact nomatch h
      split at h
      · obtain ⟨item, -, h⟩ := bind_ok_iff.mp h
        exact (checkFrameForm_eq_ok_iff hh).mp
          (NetworkBlobTransaction.checkFrameForm_of_ofItem h hw)
      · exact nomatch h

/-- Bytes decode to a network form exactly when they encode it, at a fork that has its transaction.

That is a blob transaction from Dencun, and a frame transaction from the fork of its form. -/
theorem decodeNetwork_eq_ok_iff (fork : Fork) (bytes : ByteArray) (w : NetworkBlobTransaction) :
    decodeNetwork fork bytes = .ok w ↔
      encodeNetwork fork w = .ok bytes ∧ w.tx.toTransaction.typeAddedAt ≤ fork :=
  ⟨fun h => ⟨encodeNetwork_of_decodeNetwork h, fork_le_of_decodeNetwork h⟩,
    fun ⟨h, hFork⟩ => decodeNetwork_encodeNetwork hFork h⟩

/-- Bytes that decode to a network form start with the type of its transaction. -/
theorem getElem?_zero_of_decodeNetwork {fork : Fork} {bytes : ByteArray}
    {w : NetworkBlobTransaction} (h : decodeNetwork fork bytes = .ok w) :
    bytes.data[0]? = some w.tx.type := by
  obtain ⟨payload, -, rfl⟩ := map_ok_iff.mp (encodeNetwork_of_decodeNetwork h)
  simp only [typedBytes, ByteArray.data_append]
  exact Array.getElem?_append_left (by simp)

/--
The transaction of a decoded network form is the first item of its RLP list.

A block holds the transaction alone, so its bytes, and its hash, are those of that item.
-/
theorem tx_of_decodeNetwork {fork : Fork} {bytes : ByteArray} {w : NetworkBlobTransaction}
    (h : decodeNetwork fork bytes = .ok w) :
    ∃ rest, Serialization.Rlp.decode ⟨(bytes.data.toList.drop 1).toArray⟩ =
      .ok (.list (w.tx.toItem :: rest)) := by
  unfold decodeNetwork at h
  split at h
  · exact nomatch h
  rename_i type payload hbytes
  split at h
  · obtain ⟨item, hitem, h⟩ := bind_ok_iff.mp h
    have hitem := mapError_ok_iff.mp hitem
    have hw := (NetworkBlobTransaction.toItem_of_ofItem h).1
    rw [hbytes, List.drop_one, List.tail_cons, hitem, ← hw]
    unfold NetworkBlobTransaction.toItem
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact nomatch h

/-! ## The check of the blobs -/

/-- The search finds no mismatch exactly when the commitments match. -/
theorem firstHashMismatch_eq_none_iff {hashes : List VersionedHash}
    {commitments : List KZGCommitment} :
    firstHashMismatch hashes commitments = none ↔ hashesMatch hashes commitments = true := by
  simp [hashesMatch]

/--
A mismatch that the search finds is real, and it is the first one.

The two hashes are those of the commitment and of the versioned hash at that index.
-/
theorem firstHashMismatch_eq_some {hashes : List VersionedHash}
    {commitments : List KZGCommitment} {index : Nat} {expected actual : VersionedHash}
    (h : firstHashMismatch hashes commitments = some (index, expected, actual)) :
    ∃ (hh : index < hashes.length) (hc : index < commitments.length),
      expected = kzgCommitmentToVersionedHash commitments[index] ∧ actual = hashes[index] ∧
        expected ≠ actual ∧
        ∀ (j : Nat) (hj : j < index),
          kzgCommitmentToVersionedHash (commitments[j]'(by omega)) = hashes[j]'(by omega) := by
  induction hashes generalizing commitments index with
  | nil => cases commitments <;> simp [firstHashMismatch] at h
  | cons x xs ih =>
    cases commitments with
    | nil => simp [firstHashMismatch] at h
    | cons c cs =>
      by_cases hx : kzgCommitmentToVersionedHash c = x
      -- The first pair matches, so the mismatch is in the rest, one index further.
      · simp only [firstHashMismatch, hx, ite_true, Option.map_eq_some_iff, Prod.exists,
          Prod.mk.injEq] at h
        obtain ⟨i, e, a, hi, rfl, rfl, rfl⟩ := h
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih hi
        refine ⟨by simp; omega, by simp; omega, by simpa using h₃, by simpa using h₄, h₅, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using hx
        | succ j => simpa using h₆ j (by omega)
      -- The first pair is the mismatch.
      · simp only [firstHashMismatch, hx, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, by simp, rfl, rfl, hx, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The commitments match exactly when each pair up to the shorter list matches. -/
theorem hashesMatch_eq_all (hashes : List VersionedHash) (commitments : List KZGCommitment) :
    hashesMatch hashes commitments =
      (hashes.zip commitments).all fun (h, c) => decide (kzgCommitmentToVersionedHash c = h) := by
  induction hashes generalizing commitments with
  | nil => cases commitments <;> rfl
  | cons x xs ih =>
    cases commitments with
    | nil => rfl
    | cons c cs =>
      by_cases hx : kzgCommitmentToVersionedHash c = x
      · simp only [hashesMatch, firstHashMismatch, hx, ite_true, Option.isNone_map] at ih ⊢
        simp [ih, hx]
      · simp [hashesMatch, firstHashMismatch, hx]

/-- The commitments match exactly when each one hashes to the versioned hash at its position. -/
theorem hashesMatch_iff {hashes : List VersionedHash} {commitments : List KZGCommitment}
    (hlen : hashes.length = commitments.length) :
    hashesMatch hashes commitments = true ↔
      ∀ (i : Nat) (hi : i < hashes.length),
        kzgCommitmentToVersionedHash (commitments[i]'(hlen ▸ hi)) = hashes[i] := by
  simp only [hashesMatch_eq_all, List.all_eq_true, decide_eq_true_eq, Prod.forall]
  constructor
  · intro H i hi
    exact H _ _ (List.mem_iff_getElem.mpr ⟨i, by simp [← hlen, hi], List.getElem_zip⟩)
  · intro H a b hmem
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_zip, Nat.lt_min] at hi
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact H i hi.1

/-- With one commitment per hash, the commitments match exactly when they hash to the list. -/
theorem hashesMatch_iff_map {hashes : List VersionedHash} {commitments : List KZGCommitment}
    (hlen : hashes.length = commitments.length) :
    hashesMatch hashes commitments = true ↔
      commitments.map kzgCommitmentToVersionedHash = hashes := by
  rw [hashesMatch_iff hlen, List.ext_getElem_iff]
  simp only [List.length_map, List.getElem_map]
  constructor
  · intro H
    exact ⟨hlen.symm, fun i h₁ h₂ => H i h₂⟩
  · intro ⟨_, H⟩ i hi
    exact H i (hlen ▸ hi) hi

/--
The check of blobs succeeds exactly when three conditions hold.

The counts match, each commitment hashes to its versioned hash, and the proofs verify.
-/
theorem validateBlobs_eq_ok_iff (setup : TrustedSetup) (fork : Fork) (hashes : List VersionedHash)
    (blobs : List Blob) (commitments : List KZGCommitment) (proofs : List KZGProof) :
    validateBlobs setup fork hashes blobs commitments proofs = .ok () ↔
      blobCountsMatch fork hashes blobs commitments proofs = true ∧
        hashesMatch hashes commitments = true ∧
        verifyBlobBundle setup fork blobs commitments proofs = .ok true := by
  rw [← firstHashMismatch_eq_none_iff]
  unfold validateBlobs
  cases blobCountsMatch fork hashes blobs commitments proofs <;>
    cases firstHashMismatch hashes commitments <;>
    cases verifyBlobBundle setup fork blobs commitments proofs <;>
    simp [Except.mapError, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- With the counts right, the check of blobs rejects the first mismatch that the search finds. -/
theorem validateBlobs_of_firstHashMismatch {setup : TrustedSetup} {fork : Fork}
    {hashes : List VersionedHash} {blobs : List Blob} {commitments : List KZGCommitment}
    {proofs : List KZGProof} {index : Nat} {expected actual : VersionedHash}
    (hc : blobCountsMatch fork hashes blobs commitments proofs = true)
    (hm : firstHashMismatch hashes commitments = some (index, expected, actual)) :
    validateBlobs setup fork hashes blobs commitments proofs =
      .error (.versionedHashMismatch index expected actual) := by
  simp [validateBlobs, hc, hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The counts match exactly with one hash and one commitment per blob, and the fork's proofs. -/
theorem blobCountsMatch_iff (fork : Fork) (hashes : List VersionedHash) (blobs : List Blob)
    (commitments : List KZGCommitment) (proofs : List KZGProof) :
    blobCountsMatch fork hashes blobs commitments proofs = true ↔
      hashes.length = blobs.length ∧ commitments.length = blobs.length ∧
        proofs.length = proofCount fork blobs.length := by
  simp [blobCountsMatch, and_assoc]

/--
The check of the blobs succeeds exactly when three conditions hold.

The counts match, each commitment hashes to its versioned hash, and the proofs verify.
-/
theorem validateNetwork_eq_ok_iff (setup : TrustedSetup) (fork : Fork)
    (w : NetworkBlobTransaction) :
    validateNetwork setup fork w = .ok () ↔
      checkCarriesBlobs w = .ok () ∧ countsMatch fork w = true ∧
        hashesMatch w.tx.blobVersionedHashes w.commitments = true ∧
        proofsVerify setup fork w = .ok true := by
  unfold validateNetwork
  cases hc : checkCarriesBlobs w with
  | error e => simp [bind, Except.bind]
  | ok u =>
    cases u
    simp only [bind, Except.bind, true_and]
    exact validateBlobs_eq_ok_iff setup fork _ _ _ _

/-- A network form passes the blob check exactly when its frame transaction has versioned hashes. -/
theorem checkCarriesBlobs_eq_ok_iff (w : NetworkBlobTransaction) :
    checkCarriesBlobs w = .ok () ↔ ∀ tx, w.tx = .frame tx → tx.blobVersionedHashes ≠ [] := by
  unfold checkCarriesBlobs
  cases w.tx with
  | blob tx => simp [pure, Except.pure]
  | frame tx =>
    cases h : tx.blobVersionedHashes.isEmpty <;>
      simp_all [List.isEmpty_iff, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/--
The check of the elided form succeeds exactly when five conditions hold.

A frame transaction in it has versioned hashes, and the blobs are empty.

Each versioned hash has one commitment and 128 cell proofs.

Each commitment hashes to its versioned hash.
-/
theorem validateElided_eq_ok_iff (w : NetworkBlobTransaction) :
    validateElided w = .ok () ↔
      checkCarriesBlobs w = .ok () ∧ w.blobs = [] ∧
        w.commitments.length = w.tx.blobVersionedHashes.length ∧
        w.proofs.length = proofCount .fusaka w.tx.blobVersionedHashes.length ∧
        hashesMatch w.tx.blobVersionedHashes w.commitments = true := by
  rw [← firstHashMismatch_eq_none_iff]
  unfold validateElided
  -- Case on each check, in the order of the definition.
  cases hcarry : checkCarriesBlobs w with
  | error e => simp [bind, Except.bind]
  | ok u =>
  simp only [true_and]
  cases hb : w.blobs.isEmpty <;>
    cases hc : (w.commitments.length == w.tx.blobVersionedHashes.length &&
      w.proofs.length == proofCount .fusaka w.tx.blobVersionedHashes.length) <;>
    cases hm : firstHashMismatch w.tx.blobVersionedHashes w.commitments <;>
    simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] <;>
    split <;> simp

/-- The check of the blobs rejects a frame transaction without versioned hashes. -/
theorem validateNetwork_of_frame_nil {setup : TrustedSetup} {fork : Fork}
    {w : NetworkBlobTransaction} {tx : FrameTransactions.FrameTransaction}
    (hw : w.tx = .frame tx) (hb : tx.blobVersionedHashes = []) :
    validateNetwork setup fork w = .error .frameWithoutBlobs := by
  simp [validateNetwork, checkCarriesBlobs, hw, hb, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- The check of the elided form rejects a frame transaction without versioned hashes. -/
theorem validateElided_of_frame_nil {w : NetworkBlobTransaction}
    {tx : FrameTransactions.FrameTransaction} (hw : w.tx = .frame tx)
    (hb : tx.blobVersionedHashes = []) :
    validateElided w = .error .frameWithoutBlobs := by
  simp [validateElided, checkCarriesBlobs, hw, hb, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- The check of the elided form rejects a form that holds blobs. -/
theorem validateElided_of_blobs_ne_nil {w : NetworkBlobTransaction}
    (hcarry : checkCarriesBlobs w = .ok ()) (hb : w.blobs ≠ []) :
    validateElided w = .error (.blobsNotElided w.blobs.length) := by
  have hb : w.blobs.isEmpty = false := by simpa [List.isEmpty_iff] using hb
  simp [validateElided, hcarry, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- With no blob, the check of the elided form rejects wrong counts. -/
theorem validateElided_of_counts {w : NetworkBlobTransaction}
    (hcarry : checkCarriesBlobs w = .ok ()) (hb : w.blobs = [])
    (hc : ¬(w.commitments.length = w.tx.blobVersionedHashes.length ∧
      w.proofs.length = proofCount .fusaka w.tx.blobVersionedHashes.length)) :
    validateElided w = .error (.countMismatch w.tx.blobVersionedHashes.length 0
      w.commitments.length w.proofs.length) := by
  have hc : (w.commitments.length == w.tx.blobVersionedHashes.length &&
      w.proofs.length == proofCount .fusaka w.tx.blobVersionedHashes.length) = false := by
    simpa using hc
  simp [validateElided, hcarry, hb, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- With no blob and the right counts, the check rejects the first mismatch the search finds. -/
theorem validateElided_of_firstHashMismatch {w : NetworkBlobTransaction} {index : Nat}
    {expected actual : VersionedHash} (hcarry : checkCarriesBlobs w = .ok ()) (hb : w.blobs = [])
    (hc : w.commitments.length = w.tx.blobVersionedHashes.length ∧
      w.proofs.length = proofCount .fusaka w.tx.blobVersionedHashes.length)
    (hm : firstHashMismatch w.tx.blobVersionedHashes w.commitments =
      some (index, expected, actual)) :
    validateElided w = .error (.versionedHashMismatch index expected actual) := by
  simp [validateElided, hcarry, hb, hc, hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-! ## Error codes -/

/-- A transaction error has a code of at most 22. -/
theorem TransactionError.code_le (e : TransactionError) : e.code ≤ 22 := by
  cases e <;> simp only [TransactionError.code] <;> decide

/-- Two errors with the same code come from the same constructor. -/
theorem NetworkError.code_injective (e₁ e₂ : NetworkError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  -- A transaction error has a code of at most 22, and the other codes start at 101.
  cases e₁ <;> cases e₂ <;> simp only [NetworkError.code] at h <;>
    first
    | rfl
    | exact absurd h (by decide)
    | (have hle := TransactionError.code_le ‹TransactionError›
       first | rw [h] at hle | rw [← h] at hle
       exact absurd hle (by decide))

end EthLib.Execution.Transactions
