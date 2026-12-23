module

public import EthLib.Cryptography.Proofs.Kzg.BlobBindingAdvantage
public import EthLib.Cryptography.Proofs.Kzg.CellBatchBinding

/-!
# Proofs: KZG Fiat-Shamir challenge encodings

EthLib hashes three domain-separated byte encodings for KZG challenges (EIP-4844, EIP-7594).

This module proves those three encodings are jointly injective on valid inputs.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

open EthLib.Cryptography.Kzg.BlobBinding EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Bls (Fr)
open EthLib.Base

/-- The bytes that the blob challenge hashes. -/
def blobChallengeInput (blob : Blob) (commitment : KZGCommitment) : ByteArray :=
  let degreePoly : ByteArray := ⟨(ByteOrder.toBE 16 FIELD_ELEMENTS_PER_BLOB).toArray⟩
  FIAT_SHAMIR_PROTOCOL_DOMAIN ++ degreePoly ++ ⟨blob.toArray⟩ ++ ⟨commitment.bytes.toArray⟩

/-- The bytes that the opening batch challenge hashes. -/
def batchChallengeInput (commitments : Array KZGCommitment) (zs ys : Array Fr)
    (proofs : Array KZGProof) : ByteArray :=
  let degreePoly : ByteArray := ⟨(ByteOrder.toBE 8 FIELD_ELEMENTS_PER_BLOB).toArray⟩
  let numCommitments : ByteArray := ⟨(ByteOrder.toBE 8 commitments.size).toArray⟩
  ((commitments.zip zs).zip (ys.zip proofs)).foldl
    (init := RANDOM_CHALLENGE_KZG_BATCH_DOMAIN ++ degreePoly ++ numCommitments)
    fun data ((commitment, z), (y, proof)) => data
      ++ ⟨commitment.bytes.toArray⟩
      ++ ⟨(blsFieldToBytes z).toArray⟩
      ++ ⟨(blsFieldToBytes y).toArray⟩
      ++ ⟨proof.bytes.toArray⟩

/-- The bytes that the cell batch challenge hashes. -/
def cellChallengeInput (commitments : Array KZGCommitment)
    (commitmentIndices : Array CommitmentIndex) (cellIndices : Array CellIndex)
    (cosetsEvals : Array CosetEvals) (proofs : Array KZGProof) : ByteArray :=
  let h := RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN
    ++ ⟨(ByteOrder.toBE 8 FIELD_ELEMENTS_PER_BLOB).toArray⟩
    ++ ⟨(ByteOrder.toBE 8 FIELD_ELEMENTS_PER_CELL).toArray⟩
    ++ ⟨(ByteOrder.toBE 8 commitments.size).toArray⟩
    ++ ⟨(ByteOrder.toBE 8 cellIndices.size).toArray⟩
  let h := commitments.foldl (init := h) fun h c => h ++ ⟨c.bytes.toArray⟩
  let cells := (commitmentIndices.zip cellIndices).zip (cosetsEvals.zip proofs)
  cells.foldl (init := h) fun h ((commitmentIndex, cellIndex), (evals, proof)) =>
    let h := h ++ ⟨(ByteOrder.toBE 8 commitmentIndex).toArray⟩
    let h := h ++ ⟨(ByteOrder.toBE 8 cellIndex).toArray⟩
    let h := evals.foldl (init := h) fun h ce => h ++ ⟨(blsFieldToBytes ce).toArray⟩
    h ++ ⟨proof.bytes.toArray⟩

/-- The bytes hashed for a key of the blob-binding game. -/
def keyChallengeInput : HashKey → ByteArray
  | .blob blob commitment => blobChallengeInput blob ⟨commitment⟩
  | .batch openings => batchChallengeInput (OpeningData.toBatch openings).commitments
      (OpeningData.toBatch openings).zs (OpeningData.toBatch openings).ys
      (OpeningData.toBatch openings).proofs

/-- The blob challenge hashes the blob challenge input. -/
theorem computeChallenge_eq (blob : Blob) (commitment : KZGCommitment) :
    computeChallenge blob commitment = Fr.hashToBlsField (blobChallengeInput blob commitment) := rfl

/-- The opening batch challenge hashes the opening batch input. -/
theorem computeVerifyKzgProofBatchChallenge_eq (commitments : Array KZGCommitment)
    (zs ys : Array Fr) (proofs : Array KZGProof) :
    computeVerifyKzgProofBatchChallenge commitments zs ys proofs =
      Fr.hashToBlsField (batchChallengeInput commitments zs ys proofs) := rfl

/-- The cell batch challenge hashes the cell batch input. -/
theorem computeVerifyCellKzgProofBatchChallenge_eq (commitments : Array KZGCommitment)
    (commitmentIndices : Array CommitmentIndex) (cellIndices : Array CellIndex)
    (cosetsEvals : Array CosetEvals) (proofs : Array KZGProof) :
    computeVerifyCellKzgProofBatchChallenge commitments commitmentIndices cellIndices cosetsEvals
      proofs = Fr.hashToBlsField (cellChallengeInput commitments commitmentIndices cellIndices
        cosetsEvals proofs) := rfl

/-! ## Byte lists -/

/-- The bytes of an append are the bytes of its parts. -/
private theorem data_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

/-- A left fold that appends one block per item writes the blocks in order. -/
private theorem foldl_data {α : Type} (f : ByteArray → α → ByteArray) (enc : α → List UInt8)
    (hf : ∀ d x, (f d x).data.toList = d.data.toList ++ enc x) :
    ∀ (xs : List α) (init : ByteArray),
      (xs.foldl f init).data.toList = init.data.toList ++ xs.flatMap enc
  | [], init => by rw [List.foldl_nil, List.flatMap_nil, List.append_nil]
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_data f enc hf xs, hf, List.flatMap_cons, List.append_assoc]

/-- Blocks of one width for a list have length width times list length. -/
private theorem length_flatMap_of_width {α : Type} (P : α → Prop) (enc : α → List UInt8)
    (w : Nat) (hw : ∀ x, P x → (enc x).length = w) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → (xs.flatMap enc).length = w * xs.length
  | [], _ => by rw [List.flatMap_nil, List.length_nil, List.length_nil, Nat.mul_zero]
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, hw x (h x List.mem_cons_self),
      length_flatMap_of_width P enc w hw xs (fun y hy => h y (List.mem_cons_of_mem x hy)),
      List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Fixed-width blocks from an injective encoder determine the list. -/
private theorem flatMap_injOn {α : Type} (P : α → Prop) (enc : α → List UInt8) (w : Nat)
    (hw0 : 0 < w) (hw : ∀ x, P x → (enc x).length = w)
    (hinj : ∀ x y, P x → P y → enc x = enc y → x = y) :
    ∀ xs ys : List α, (∀ x ∈ xs, P x) → (∀ y ∈ ys, P y) →
      xs.flatMap enc = ys.flatMap enc → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
    have h1 := congrArg List.length h
    rw [List.flatMap_cons, List.length_append, hw y (hy y List.mem_cons_self), List.flatMap_nil,
      List.length_nil] at h1
    omega
  | x :: xs, [], hx, _, h => by
    have h1 := congrArg List.length h
    rw [List.flatMap_cons, List.length_append, hw x (hx x List.mem_cons_self), List.flatMap_nil,
      List.length_nil] at h1
    omega
  | x :: xs, y :: ys, hx, hy, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have hpx := hx x List.mem_cons_self
    have hpy := hy y List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hw x hpx, hw y hpy])
    rw [hinj x y hpx hpy h1, flatMap_injOn P enc w hw0 hw hinj xs ys
      (fun z hz => hx z (List.mem_cons_of_mem x hz))
      (fun z hz => hy z (List.mem_cons_of_mem y hz)) h2]

/-- Canonical field-element encoding is injective on byte lists. -/
private theorem blsFieldToBytes_toList_inj {x y : Fr}
    (h : (blsFieldToBytes x).toList = (blsFieldToBytes y).toList) : x = y := by
  have h1 := congrArg bytesToBlsField (Vector.toList_inj.mp h)
  rw [bytesToBlsField_blsFieldToBytes, bytesToBlsField_blsFieldToBytes] at h1
  exact Except.ok.inj h1

/-- Eight big-endian bytes determine a natural number below `2^64`. -/
private theorem toBE_toList_inj {x y : Nat} (hx : x < UInt64.size) (hy : y < UInt64.size)
    (h : (ByteOrder.toBE 8 x).toList = (ByteOrder.toBE 8 y).toList) : x = y :=
  ByteOrder.toBE_inj (n := 8) hx hy (Vector.toList_inj.mp h)

/-- The bytes of the blob challenge: tag, degree bound, blob and commitment. -/
private theorem blobChallengeInput_data (blob : Blob) (commitment : KZGCommitment) :
    (blobChallengeInput blob commitment).data.toList = FIAT_SHAMIR_PROTOCOL_DOMAIN.data.toList ++
      ((ByteOrder.toBE 16 FIELD_ELEMENTS_PER_BLOB).toList ++ (blob.toList ++
        commitment.bytes.toList)) := by
  simp only [blobChallengeInput, data_append, List.append_assoc]
  rfl

/-- The encoded bytes of one opening. -/
private def openingBytes (o : OpeningData) : List UInt8 :=
  o.commitment.toList ++ ((blsFieldToBytes o.z).toList ++ ((blsFieldToBytes o.y).toList ++
    o.proof.toList))

/-- The four arrays of a batch built from one list zip back to that list. -/
private theorem zip_toBatch (openings : List OpeningData) :
    (((OpeningData.toBatch openings).commitments.zip (OpeningData.toBatch openings).zs).zip
      ((OpeningData.toBatch openings).ys.zip (OpeningData.toBatch openings).proofs)).toList =
      openings.map fun o => ((KZGCommitment.mk o.commitment, o.z), (o.y, KZGProof.mk o.proof)) := by
  simp only [OpeningData.toBatch, List.zip_toArray, List.toList_toArray, List.zip_map']

/-- The bytes of the opening batch challenge: tag, header and opening blocks. -/
private theorem batchChallengeInput_data (openings : List OpeningData) :
    (keyChallengeInput (.batch openings)).data.toList =
      RANDOM_CHALLENGE_KZG_BATCH_DOMAIN.data.toList ++
        ((ByteOrder.toBE 8 FIELD_ELEMENTS_PER_BLOB).toList ++
          ((ByteOrder.toBE 8 openings.length).toList ++ openings.flatMap openingBytes)) := by
  simp only [keyChallengeInput, batchChallengeInput]
  rw [← Array.foldl_toList, zip_toBatch, List.foldl_map]
  rw [foldl_data _ openingBytes (fun d o => by simp only [data_append, List.append_assoc]; rfl)]
  simp only [data_append, List.append_assoc]
  simp only [OpeningData.toBatch, List.size_toArray, List.length_map]
  rfl

/-- The encoded bytes of one cell entry. -/
private def cellBlock (x : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof)) : List UInt8 :=
  (ByteOrder.toBE 8 x.1.1).toList ++ ((ByteOrder.toBE 8 x.1.2).toList ++
    (x.2.1.toList.flatMap (fun v => (blsFieldToBytes v).toList) ++ x.2.2.bytes.toList))

/-- The bytes of the cell batch challenge: tag, header, commitments and cell blocks. -/
private theorem cellChallengeInput_data (commitments : Array KZGCommitment)
    (commitmentIndices : Array CommitmentIndex) (cellIndices : Array CellIndex)
    (cosetsEvals : Array CosetEvals) (proofs : Array KZGProof) :
    -- The cell batch challenge bytes concatenate the domain tag, header, commitments and cells.
    (cellChallengeInput commitments commitmentIndices cellIndices cosetsEvals proofs).data.toList =
      RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN.data.toList ++
      ((ByteOrder.toBE 8 FIELD_ELEMENTS_PER_BLOB).toList ++
      ((ByteOrder.toBE 8 FIELD_ELEMENTS_PER_CELL).toList ++
      ((ByteOrder.toBE 8 commitments.size).toList ++ ((ByteOrder.toBE 8 cellIndices.size).toList ++
      (commitments.toList.flatMap (fun c => c.bytes.toList) ++
        ((commitmentIndices.zip cellIndices).zip (cosetsEvals.zip proofs)).toList.flatMap
          cellBlock))))) := by
  simp only [cellChallengeInput, ← Array.foldl_toList]
  rw [foldl_data _ cellBlock ?step, foldl_data _ (fun c => c.bytes.toList)
    (fun d c => by simp only [data_append]; rfl)]
  · simp only [data_append, List.append_assoc]
    rfl
  · intro d x
    obtain ⟨⟨k, i⟩, e, p⟩ := x
    dsimp only
    rw [data_append, foldl_data _ (fun v => (blsFieldToBytes v).toList)
      (fun d v => by simp only [data_append]; rfl)]
    simp only [data_append, List.append_assoc, cellBlock]
    rfl

/-! ## Domain tags and injectivity -/

/-- The blob tag has 16 bytes. -/
private theorem length_fiat : FIAT_SHAMIR_PROTOCOL_DOMAIN.data.toList.length = 16 := by decide

/-- The opening batch tag has 16 bytes. -/
private theorem length_batch : RANDOM_CHALLENGE_KZG_BATCH_DOMAIN.data.toList.length = 16 := by
  decide

/-- The cell batch tag has 16 bytes. -/
private theorem length_cell : RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN.data.toList.length = 16 := by
  decide

/-- The blob tag differs from the opening batch tag. -/
private theorem fiat_ne_batch :
    FIAT_SHAMIR_PROTOCOL_DOMAIN.data.toList ≠ RANDOM_CHALLENGE_KZG_BATCH_DOMAIN.data.toList := by
  decide

/-- The blob tag differs from the cell batch tag. -/
private theorem fiat_ne_cell :
    FIAT_SHAMIR_PROTOCOL_DOMAIN.data.toList ≠
      RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN.data.toList := by
  decide

/-- The opening batch tag differs from the cell batch tag. -/
private theorem batch_ne_cell : RANDOM_CHALLENGE_KZG_BATCH_DOMAIN.data.toList ≠
    RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN.data.toList := by
  decide

/-- Two byte lists starting with distinct tags of equal length differ. -/
private theorem ne_of_tags {t t' r r' : List UInt8} (hl : t.length = t'.length) (ht : t ≠ t') :
    t ++ r ≠ t' ++ r' := fun h => ht (List.append_inj h hl).1

/-- The block of an opening determines the opening. -/
private theorem openingBytes_inj {o o' : OpeningData} (h : openingBytes o = openingBytes o') :
    o = o' := by
  obtain ⟨c, z, y, p⟩ := o
  obtain ⟨c', z', y', p'⟩ := o'
  simp only [openingBytes] at h
  obtain ⟨hc, h⟩ := List.append_inj h (by simp)
  obtain ⟨hz, h⟩ := List.append_inj h (by simp)
  obtain ⟨hy, hp⟩ := List.append_inj h (by simp)
  rw [Vector.toList_inj.mp hc, blsFieldToBytes_toList_inj hz, blsFieldToBytes_toList_inj hy,
    Vector.toList_inj.mp hp]

/-- The block of an opening has 160 bytes. -/
private theorem length_openingBytes (o : OpeningData) : (openingBytes o).length = 160 := by
  simp [openingBytes]

/-- Distinct keys of the blob-binding game hash distinct bytes. -/
theorem keyChallengeInput_injective : Function.Injective keyChallengeInput := by
  intro k k' h
  have hd := congrArg (fun x : ByteArray => x.data.toList) h
  cases k with
  | blob b c =>
    cases k' with
    | blob b' c' =>
      simp only [keyChallengeInput, blobChallengeInput_data] at hd
      have h1 := List.append_cancel_left (List.append_cancel_left hd)
      obtain ⟨hb, hc⟩ := List.append_inj h1 (by simp)
      rw [Vector.toList_inj.mp hb, Vector.toList_inj.mp hc]
    | batch os' =>
      rw [batchChallengeInput_data] at hd
      simp only [keyChallengeInput, blobChallengeInput_data] at hd
      exact absurd hd (ne_of_tags (length_fiat.trans length_batch.symm) fiat_ne_batch)
  | batch os =>
    cases k' with
    | blob b' c' =>
      rw [batchChallengeInput_data] at hd
      simp only [keyChallengeInput, blobChallengeInput_data] at hd
      exact absurd hd (ne_of_tags (length_batch.trans length_fiat.symm) fiat_ne_batch.symm)
    | batch os' =>
      rw [batchChallengeInput_data, batchChallengeInput_data] at hd
      have h1 := List.append_cancel_left (List.append_cancel_left hd)
      obtain ⟨-, h2⟩ := List.append_inj h1 (by simp)
      rw [flatMap_injOn (fun _ => True) openingBytes 160 (by omega)
        (fun o _ => length_openingBytes o) (fun _ _ _ _ h => openingBytes_inj h) os os'
        (fun _ _ => trivial) (fun _ _ => trivial) h2]

/-- The 48 bytes of a commitment determine it. -/
private theorem kzgCommitment_eq {c c' : KZGCommitment} (h : c.bytes.toList = c'.bytes.toList) :
    c = c' := by
  obtain ⟨b⟩ := c
  obtain ⟨b'⟩ := c'
  exact congrArg KZGCommitment.mk (Vector.toList_inj.mp h)

/-- The 48 bytes of a proof determine it. -/
private theorem kzgProof_eq {p p' : KZGProof} (h : p.bytes.toList = p'.bytes.toList) : p = p' := by
  obtain ⟨b⟩ := p
  obtain ⟨b'⟩ := p'
  exact congrArg KZGProof.mk (Vector.toList_inj.mp h)

/-- A cell entry whose indices fit in 8 bytes and which holds 64 values. -/
private def CellFits (x : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof)) : Prop :=
  x.1.1 < UInt64.size ∧ x.1.2 < UInt64.size ∧ x.2.1.size = FIELD_ELEMENTS_PER_CELL

/-- The values of a cell take 32 bytes each. -/
private theorem length_values (e : CosetEvals) :
    (e.toList.flatMap fun v => (blsFieldToBytes v).toList).length = 32 * e.size := by
  rw [length_flatMap_of_width (fun _ => True) _ 32 (fun v _ => Vector.length_toList) _
    (fun _ _ => trivial), Array.length_toList]

/-- A fitting cell entry encodes to 2112 bytes. -/
private theorem length_cellBlock (x : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof))
    (hx : CellFits x) : (cellBlock x).length = 2112 := by
  simp only [cellBlock, List.length_append, Vector.length_toList, length_values, hx.2.2]
  rfl

/-- The encoded block of a fitting cell determines the cell entry. -/
private theorem cellBlock_injOn (x y : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof))
    (hx : CellFits x) (hy : CellFits y) (h : cellBlock x = cellBlock y) : x = y := by
  obtain ⟨⟨k, i⟩, e, p⟩ := x
  obtain ⟨⟨k', i'⟩, e', p'⟩ := y
  obtain ⟨hk, hi, he⟩ := hx
  obtain ⟨hk', hi', he'⟩ := hy
  dsimp only at hk hi he hk' hi' he'
  simp only [cellBlock] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  obtain ⟨h2, h⟩ := List.append_inj h (by simp)
  obtain ⟨h3, h4⟩ := List.append_inj h (by rw [length_values, length_values, he, he'])
  have h5 := flatMap_injOn (fun _ => True) _ 32 (by omega) (fun v _ => Vector.length_toList)
    (fun _ _ _ _ h => blsFieldToBytes_toList_inj h) _ _ (fun _ _ => trivial) (fun _ _ => trivial) h3
  rw [toBE_toList_inj hk hk' h1, toBE_toList_inj hi hi' h2, Array.ext' h5, kzgProof_eq h4]

/-- Four lists of equal length are determined by their nested zip. -/
private theorem zip4_inj {α β γ δ : Type} {a a' : List α} {b b' : List β} {c c' : List γ}
    {d d' : List δ}
    (ha : a.length = b.length) (hc : c.length = b.length) (hd : d.length = b.length)
    (ha' : a'.length = b'.length) (hc' : c'.length = b'.length) (hd' : d'.length = b'.length)
    (h : (a.zip b).zip (c.zip d) = (a'.zip b').zip (c'.zip d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e1 : ((a.zip b).zip (c.zip d)).unzip = (a.zip b, c.zip d) :=
    List.unzip_zip (by rw [List.length_zip, List.length_zip, ha, hc, hd])
  have e2 : ((a'.zip b').zip (c'.zip d')).unzip = (a'.zip b', c'.zip d') :=
    List.unzip_zip (by rw [List.length_zip, List.length_zip, ha', hc', hd'])
  have h1 := congrArg List.unzip h
  rw [e1, e2] at h1
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 := congrArg List.unzip h2
  have h5 := congrArg List.unzip h3
  rw [List.unzip_zip ha, List.unzip_zip ha'] at h4
  rw [List.unzip_zip (hc.trans hd.symm), List.unzip_zip (hc'.trans hd'.symm)] at h5
  obtain ⟨h6, h7⟩ := Prod.mk.inj h4
  obtain ⟨h8, h9⟩ := Prod.mk.inj h5
  exact ⟨h6, h7, h8, h9⟩

/-- Every zipped cell of a well-formed batch fits. -/
private theorem cellFits_of_mem {k : Array CommitmentIndex} {i : Array CellIndex}
    {e : Array CosetEvals} {p : Array KZGProof}
    (hev : ∀ x ∈ e, x.size = FIELD_ELEMENTS_PER_CELL)
    (hk : ∀ n ∈ k, n < UInt64.size) (hi : ∀ n ∈ i, n < UInt64.size) :
    ∀ x ∈ ((k.zip i).zip (e.zip p)).toList, CellFits x := by
  intro x hx
  rw [Array.toList_zip, Array.toList_zip, Array.toList_zip] at hx
  obtain ⟨h1, h2⟩ := List.of_mem_zip hx
  obtain ⟨h3, h4⟩ := List.of_mem_zip h1
  obtain ⟨h5, -⟩ := List.of_mem_zip h2
  exact ⟨hk _ (Array.mem_toList_iff.mp h3), hi _ (Array.mem_toList_iff.mp h4),
    hev _ (Array.mem_toList_iff.mp h5)⟩

/-- The zipped cells of arrays of equal length have that length. -/
private theorem length_zip4 {k : Array CommitmentIndex} {i : Array CellIndex}
    {e : Array CosetEvals} {p : Array KZGProof}
    (hk : k.size = i.size) (he : e.size = i.size) (hp : p.size = i.size) :
    ((k.zip i).zip (e.zip p)).toList.length = i.size := by
  simp only [Array.length_toList, Array.size_zip, hk, he, hp, min_self]

/-- Two well-formed cell batches that encode to the same bytes are equal. -/
theorem cellChallengeInput_injOn {c c' : Array KZGCommitment} {k k' : Array CommitmentIndex}
    {i i' : Array CellIndex} {e e' : Array CosetEvals} {p p' : Array KZGProof}
    -- The first batch has matching array lengths.
    (hk : k.size = i.size)
    -- Its evaluations match the cell count.
    (he : e.size = i.size)
    -- Its proofs match the cell count.
    (hp : p.size = i.size)
    -- Each cell in the first batch holds 64 field elements.
    (hev : ∀ x ∈ e, x.size = FIELD_ELEMENTS_PER_CELL)
    -- The cell count of the first batch fits in 8 bytes.
    (hn : i.size < UInt64.size)
    -- Every commitment index of the first batch fits in 8 bytes.
    (hki : ∀ n ∈ k, n < UInt64.size)
    -- Every cell index of the first batch fits in 8 bytes.
    (hii : ∀ n ∈ i, n < UInt64.size)
    -- The second batch has matching array lengths.
    (hk' : k'.size = i'.size)
    -- Its evaluations match its cell count.
    (he' : e'.size = i'.size)
    -- Its proofs match its cell count.
    (hp' : p'.size = i'.size)
    -- Each cell in the second batch holds 64 field elements.
    (hev' : ∀ x ∈ e', x.size = FIELD_ELEMENTS_PER_CELL)
    -- The cell count of the second batch fits in 8 bytes.
    (hn' : i'.size < UInt64.size)
    -- Every commitment index of the second batch fits in 8 bytes.
    (hki' : ∀ n ∈ k', n < UInt64.size)
    -- Every cell index of the second batch fits in 8 bytes.
    (hii' : ∀ n ∈ i', n < UInt64.size)
    -- Both cell batches encode to the same byte string.
    (same : cellChallengeInput c k i e p = cellChallengeInput c' k' i' e' p') :
    -- Their commitment arrays agree.
    c = c' ∧
      -- Their commitment index arrays agree.
      k = k' ∧
      -- Their cell index arrays agree.
      i = i' ∧
      -- Their evaluation arrays agree.
      e = e' ∧
      -- Their proof arrays agree.
      p = p' := by
  have hd := congrArg (fun x : ByteArray => x.data.toList) same
  rw [cellChallengeInput_data, cellChallengeInput_data] at hd
  have h1 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hd))
  obtain ⟨-, h2⟩ := List.append_inj h1 (by simp)
  obtain ⟨hm, h3⟩ := List.append_inj h2 (by simp)
  have him := toBE_toList_inj hn hn' hm
  have hz := cellFits_of_mem (p := p) hev hki hii
  have hz' := cellFits_of_mem (p := p') hev' hki' hii'
  obtain ⟨hC, hF⟩ := List.append_inj' h3 (by
    rw [length_flatMap_of_width CellFits cellBlock 2112 length_cellBlock _ hz,
      length_flatMap_of_width CellFits cellBlock 2112 length_cellBlock _ hz',
      length_zip4 hk he hp, length_zip4 hk' he' hp', him])
  have hcs := flatMap_injOn (fun _ => True) (fun c : KZGCommitment => c.bytes.toList) 48 (by omega)
    (fun _ _ => Vector.length_toList) (fun _ _ _ _ h => kzgCommitment_eq h) _ _
    (fun _ _ => trivial) (fun _ _ => trivial) hC
  have hZ := flatMap_injOn CellFits cellBlock 2112 (by omega) length_cellBlock cellBlock_injOn
    _ _ hz hz' hF
  rw [Array.toList_zip, Array.toList_zip, Array.toList_zip, Array.toList_zip, Array.toList_zip,
    Array.toList_zip] at hZ
  obtain ⟨h4, h5, h6, h7⟩ := zip4_inj (by simp [hk]) (by simp [he]) (by simp [hp])
    (by simp [hk']) (by simp [he']) (by simp [hp']) hZ
  exact ⟨Array.ext' hcs, Array.ext' h4, Array.ext' h5, Array.ext' h6, Array.ext' h7⟩

/-- No key of the blob-binding game encodes to the bytes of a cell batch. -/
theorem keyChallengeInput_ne_cellChallengeInput (key : HashKey) (c : Array KZGCommitment)
    (k : Array CommitmentIndex) (i : Array CellIndex) (e : Array CosetEvals) (p : Array KZGProof) :
    keyChallengeInput key ≠ cellChallengeInput c k i e p := by
  intro h
  have hd := congrArg (fun x : ByteArray => x.data.toList) h
  rw [cellChallengeInput_data] at hd
  cases key with
  | blob b cm =>
    simp only [keyChallengeInput, blobChallengeInput_data] at hd
    exact ne_of_tags (length_fiat.trans length_cell.symm) fiat_ne_cell hd
  | batch os =>
    rw [batchChallengeInput_data] at hd
    exact ne_of_tags (length_batch.trans length_cell.symm) batch_ne_cell hd

end EthLib.Cryptography.Kzg
