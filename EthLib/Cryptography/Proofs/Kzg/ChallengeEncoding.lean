module

public import EthLib.Cryptography.Proofs.Kzg.BlobBindingGame
public import EthLib.Cryptography.Proofs.Kzg.CellBatchBinding
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.List

/-!
# Proofs: KZG Fiat-Shamir challenge encodings

The three KZG challenges hash three byte encodings, each led by its own 16-byte domain tag.

The blob and batch challenges come from [EIP-4844, Cryptographic helpers][eip-4844].

The cell batch challenge comes from [EIP-7594, Networking][eip-7594].

Distinct keys of the blob-binding game encode to distinct bytes, as do well-formed cell batches.

A random oracle on those keys is then one on the bytes that the real hash reads.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#cryptographic-helpers
[eip-7594]: https://eips.ethereum.org/EIPS/eip-7594#networking
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

open EthLib.Cryptography.Kzg.Constants
open EthLib.Cryptography.Bls (Fr)
open EthLib.Base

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

/-- Eight big-endian bytes determine a natural number below `2^64`. -/
private theorem toBE_toList_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : (ByteOrder.toBE 8 x).toList = (ByteOrder.toBE 8 y).toList) : x = y :=
  ByteOrder.toBE_inj (n := 8) hx hy (Vector.toList_inj.mp h)

/-- The 32 bytes of a field element determine it. -/
private theorem blsFieldToBytes_toList_inj (x y : Fr)
    (h : (blsFieldToBytes x).toList = (blsFieldToBytes y).toList) : x = y :=
  blsFieldToBytes_injective (Vector.toList_inj.mp h)

/-- The 48 bytes of a commitment determine it. -/
private theorem kzgCommitment_inj (c c' : KZGCommitment) (h : c.bytes.toList = c'.bytes.toList) :
    c = c' := by
  cases c
  cases c'
  exact congrArg KZGCommitment.mk (Vector.toList_inj.mp h)

/-- The 48 bytes of a proof determine it. -/
private theorem kzgProof_inj (p p' : KZGProof) (h : p.bytes.toList = p'.bytes.toList) :
    p = p' := by
  cases p
  cases p'
  exact congrArg KZGProof.mk (Vector.toList_inj.mp h)

/-! ## Domain tags -/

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

/-! ## The blob-binding game -/

namespace BlobBinding

/-- The bytes that the real hash reads for a key of the blob-binding game. -/
def HashKey.challengeInput : HashKey → ByteArray
  | .blob b commitment => blobChallengeInput b ⟨commitment⟩
  | .batch openings =>
    let batch := OpeningData.toBatch openings
    openingBatchChallengeInput batch.commitments batch.zs batch.ys batch.proofs

/-- The bytes of the blob challenge: tag, degree bound, blob and commitment. -/
private theorem blobChallengeInput_data (blob : Blob) (commitment : KZGCommitment) :
    (blobChallengeInput blob commitment).data.toList = FIAT_SHAMIR_PROTOCOL_DOMAIN.data.toList ++
      ((ByteOrder.toBE 16 FIELD_ELEMENTS_PER_BLOB).toList ++ (blob.toList ++
        commitment.bytes.toList)) := by
  simp only [blobChallengeInput, data_append, List.append_assoc]
  rfl

/-- The encoded bytes of one opening: commitment, `z`, `y` and proof. -/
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
    (HashKey.challengeInput (.batch openings)).data.toList =
      RANDOM_CHALLENGE_KZG_BATCH_DOMAIN.data.toList ++
        ((ByteOrder.toBE 8 FIELD_ELEMENTS_PER_BLOB).toList ++
          ((ByteOrder.toBE 8 openings.length).toList ++ openings.flatMap openingBytes)) := by
  simp only [HashKey.challengeInput, openingBatchChallengeInput]
  rw [← Array.foldl_toList, zip_toBatch, List.foldl_map]
  rw [foldl_data _ openingBytes (fun d o => by simp only [data_append, List.append_assoc]; rfl)]
  simp only [data_append, List.append_assoc]
  simp only [OpeningData.toBatch, List.size_toArray, List.length_map]
  rfl

/-- The block of an opening determines the opening. -/
private theorem openingBytes_inj (o o' : OpeningData) (h : openingBytes o = openingBytes o') :
    o = o' := by
  obtain ⟨c, z, y, p⟩ := o
  obtain ⟨c', z', y', p'⟩ := o'
  simp only [openingBytes] at h
  obtain ⟨hc, h⟩ := List.append_inj h (by simp)
  obtain ⟨hz, h⟩ := List.append_inj h (by simp)
  obtain ⟨hy, hp⟩ := List.append_inj h (by simp)
  rw [Vector.toList_inj.mp hc, blsFieldToBytes_toList_inj z z' hz,
    blsFieldToBytes_toList_inj y y' hy, Vector.toList_inj.mp hp]

/-- The block of an opening has 160 bytes. -/
private theorem length_openingBytes (o : OpeningData) : (openingBytes o).length = 160 := by
  simp [openingBytes]

/-- Distinct keys of the blob-binding game encode to distinct bytes. -/
theorem HashKey.challengeInput_injective : Function.Injective HashKey.challengeInput := by
  intro k k' h
  have hd := congrArg (fun x : ByteArray => x.data.toList) h
  cases k with
  | blob b c =>
    cases k' with
    | blob b' c' =>
      simp only [HashKey.challengeInput, blobChallengeInput_data] at hd
      have h1 := List.append_cancel_left (List.append_cancel_left hd)
      obtain ⟨hb, hc⟩ := List.append_inj h1 (by simp)
      rw [Vector.toList_inj.mp hb, Vector.toList_inj.mp hc]
    | batch os' =>
      rw [batchChallengeInput_data] at hd
      simp only [HashKey.challengeInput, blobChallengeInput_data] at hd
      exact absurd hd (ne_of_tags (length_fiat.trans length_batch.symm) fiat_ne_batch)
  | batch os =>
    cases k' with
    | blob b' c' =>
      rw [batchChallengeInput_data] at hd
      simp only [HashKey.challengeInput, blobChallengeInput_data] at hd
      exact absurd hd (ne_of_tags (length_batch.trans length_fiat.symm) fiat_ne_batch.symm)
    | batch os' =>
      rw [batchChallengeInput_data, batchChallengeInput_data] at hd
      have h1 := List.append_cancel_left (List.append_cancel_left hd)
      obtain ⟨-, h2⟩ := List.append_inj h1 (by simp)
      rw [flatMap_inj_of_length (n := 160) (by omega) length_openingBytes openingBytes_inj h2]

end BlobBinding

/-! ## The cell batch game -/

/-- The bytes that the real hash reads for a batch of cells. -/
def CellBatch.challengeInput (x : CellBatch) : ByteArray :=
  cellBatchChallengeInput x.commitments x.commitmentIndices x.cellIndices x.cosetsEvals x.proofs

/-- A batch of cells with arrays of one length and fixed-width fields. -/
structure CellBatch.WellFormed (x : CellBatch) : Prop where
  /-- One commitment index per cell. -/
  commitmentIndices_size : x.commitmentIndices.size = x.cellIndices.size
  /-- One array of values per cell. -/
  cosetsEvals_size : x.cosetsEvals.size = x.cellIndices.size
  /-- One proof per cell. -/
  proofs_size : x.proofs.size = x.cellIndices.size
  /-- Each cell holds 64 values. -/
  cosetEvals_size : ∀ e ∈ x.cosetsEvals, e.size = FIELD_ELEMENTS_PER_CELL
  /-- The number of cells fits in 8 bytes. -/
  cellCount_lt : x.cellIndices.size < 2 ^ 64
  /-- Each commitment index fits in 8 bytes. -/
  commitmentIndex_lt : ∀ n ∈ x.commitmentIndices, n < 2 ^ 64
  /-- Each cell index fits in 8 bytes. -/
  cellIndex_lt : ∀ n ∈ x.cellIndices, n < 2 ^ 64

/-- The encoded bytes of one cell: its two indices, its values and its proof. -/
private def cellBlock (x : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof)) : List UInt8 :=
  (ByteOrder.toBE 8 x.1.1).toList ++ ((ByteOrder.toBE 8 x.1.2).toList ++
    (x.2.1.toList.flatMap (fun v => (blsFieldToBytes v).toList) ++ x.2.2.bytes.toList))

/-- The cells of a batch, zipped in the order that the hash reads them. -/
private def CellBatch.cells (x : CellBatch) :
    List ((CommitmentIndex × CellIndex) × (CosetEvals × KZGProof)) :=
  ((x.commitmentIndices.zip x.cellIndices).zip (x.cosetsEvals.zip x.proofs)).toList

/-- The bytes of the cell batch challenge: tag, header, commitments and cell blocks. -/
private theorem cellChallengeInput_data (x : CellBatch) :
    -- The tag comes first.
    x.challengeInput.data.toList = RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN.data.toList ++
      -- Then the blob and cell sizes, the number of commitments and the number of cells.
      ((ByteOrder.toBE 8 FIELD_ELEMENTS_PER_BLOB).toList ++
      ((ByteOrder.toBE 8 FIELD_ELEMENTS_PER_CELL).toList ++
      ((ByteOrder.toBE 8 x.commitments.size).toList ++
      ((ByteOrder.toBE 8 x.cellIndices.size).toList ++
      -- Then the commitments and the cell blocks.
      (x.commitments.toList.flatMap (fun c => c.bytes.toList) ++
        x.cells.flatMap cellBlock))))) := by
  simp only [CellBatch.challengeInput, cellBatchChallengeInput, CellBatch.cells,
    ← Array.foldl_toList]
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

/-- A cell whose indices fit in 8 bytes and which holds 64 values. -/
private def CellFits (x : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof)) : Prop :=
  x.1.1 < 2 ^ 64 ∧ x.1.2 < 2 ^ 64 ∧ x.2.1.size = FIELD_ELEMENTS_PER_CELL

/-- The values of a cell take 32 bytes each. -/
private theorem length_values (e : CosetEvals) :
    (e.toList.flatMap fun v => (blsFieldToBytes v).toList).length = 32 * e.size := by
  rw [length_flatMap_eq_mul (fun v _ => Vector.length_toList), Array.length_toList]

/-- A fitting cell encodes to 2112 bytes: two 8-byte indices, 64 values of 32 bytes, a proof. -/
private theorem length_cellBlock (x : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof))
    (hx : CellFits x) : (cellBlock x).length = 2112 := by
  simp only [cellBlock, List.length_append, Vector.length_toList, length_values, hx.2.2]
  rfl

/-- The block of a fitting cell determines the cell. -/
private theorem cellBlock_inj (x y : (CommitmentIndex × CellIndex) × (CosetEvals × KZGProof))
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
  have h5 := flatMap_inj_of_length (n := 32) (by omega) (fun _ => Vector.length_toList)
    blsFieldToBytes_toList_inj h3
  rw [toBE_toList_inj hk hk' h1, toBE_toList_inj hi hi' h2, Array.ext' h5, kzgProof_inj p p' h4]

/-- Every cell of a well-formed batch fits. -/
private theorem cellFits_of_wellFormed {x : CellBatch} (hx : x.WellFormed) :
    ∀ y ∈ x.cells, CellFits y := by
  intro y hy
  rw [CellBatch.cells, Array.toList_zip, Array.toList_zip, Array.toList_zip] at hy
  obtain ⟨h1, h2⟩ := List.of_mem_zip hy
  obtain ⟨h3, h4⟩ := List.of_mem_zip h1
  obtain ⟨h5, -⟩ := List.of_mem_zip h2
  exact ⟨hx.commitmentIndex_lt _ (Array.mem_toList_iff.mp h3),
    hx.cellIndex_lt _ (Array.mem_toList_iff.mp h4),
    hx.cosetEvals_size _ (Array.mem_toList_iff.mp h5)⟩

/-- A well-formed batch has one zipped cell per cell index. -/
private theorem length_cells {x : CellBatch} (hx : x.WellFormed) :
    x.cells.length = x.cellIndices.size := by
  simp only [CellBatch.cells, Array.length_toList, Array.size_zip, hx.commitmentIndices_size,
    hx.cosetsEvals_size, hx.proofs_size, min_self]

/-- Four lists of equal length are determined by their nested zip. -/
private theorem zip4_inj {α β γ δ : Type} {a a' : List α} {b b' : List β} {c c' : List γ}
    {d d' : List δ}
    (ha : a.length = b.length) (hc : c.length = b.length) (hd : d.length = b.length)
    (ha' : a'.length = b'.length) (hc' : c'.length = b'.length) (hd' : d'.length = b'.length)
    (h : (a.zip b).zip (c.zip d) = (a'.zip b').zip (c'.zip d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := congrArg List.unzip h
  rw [List.unzip_zip (by simp [ha, hc, hd]), List.unzip_zip (by simp [ha', hc', hd'])] at h1
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 := congrArg List.unzip h2
  have h5 := congrArg List.unzip h3
  rw [List.unzip_zip ha, List.unzip_zip ha'] at h4
  rw [List.unzip_zip (hc.trans hd.symm), List.unzip_zip (hc'.trans hd'.symm)] at h5
  exact ⟨(Prod.mk.inj h4).1, (Prod.mk.inj h4).2, (Prod.mk.inj h5).1, (Prod.mk.inj h5).2⟩

/-- Distinct well-formed batches of cells encode to distinct bytes. -/
theorem CellBatch.challengeInput_injOn :
    Set.InjOn CellBatch.challengeInput {x | x.WellFormed} := by
  intro x hx x' hx' same
  have hd := congrArg (fun b : ByteArray => b.data.toList) same
  rw [cellChallengeInput_data, cellChallengeInput_data] at hd
  have h1 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hd))
  obtain ⟨-, h2⟩ := List.append_inj h1 (by simp)
  obtain ⟨hm, h3⟩ := List.append_inj h2 (by simp)
  have hn := toBE_toList_inj hx.cellCount_lt hx'.cellCount_lt hm
  -- The cell blocks of both batches have the same length, so the commitments split off.
  obtain ⟨hC, hF⟩ := List.append_inj' h3 (by
    rw [length_flatMap_eq_mul (fun y hy => length_cellBlock y (cellFits_of_wellFormed hx y hy)),
      length_flatMap_eq_mul (fun y hy => length_cellBlock y (cellFits_of_wellFormed hx' y hy)),
      length_cells hx, length_cells hx', hn])
  have hcs := flatMap_inj_of_length (n := 48) (by omega) (fun _ => Vector.length_toList)
    kzgCommitment_inj hC
  have hZ := flatMap_inj_of_length_of_forall_mem (n := 2112) (by omega) length_cellBlock
    cellBlock_inj (cellFits_of_wellFormed hx) (cellFits_of_wellFormed hx') hF
  simp only [CellBatch.cells, Array.toList_zip] at hZ
  obtain ⟨h4, h5, h6, h7⟩ := zip4_inj (by simp [hx.commitmentIndices_size])
    (by simp [hx.cosetsEvals_size]) (by simp [hx.proofs_size])
    (by simp [hx'.commitmentIndices_size]) (by simp [hx'.cosetsEvals_size])
    (by simp [hx'.proofs_size]) hZ
  obtain ⟨c, k, i, e, p⟩ := x
  obtain ⟨c', k', i', e', p'⟩ := x'
  dsimp only at hcs h4 h5 h6 h7
  rw [Array.ext' hcs, Array.ext' h4, Array.ext' h5, Array.ext' h6, Array.ext' h7]

/-- No key of the blob-binding game encodes to the bytes of a batch of cells. -/
theorem BlobBinding.HashKey.challengeInput_ne_cellBatch (key : BlobBinding.HashKey)
    (x : CellBatch) : key.challengeInput ≠ x.challengeInput := by
  intro h
  have hd := congrArg (fun b : ByteArray => b.data.toList) h
  rw [cellChallengeInput_data] at hd
  cases key with
  | blob b cm =>
    simp only [BlobBinding.HashKey.challengeInput, BlobBinding.blobChallengeInput_data] at hd
    exact ne_of_tags (length_fiat.trans length_cell.symm) fiat_ne_cell hd
  | batch os =>
    rw [BlobBinding.batchChallengeInput_data] at hd
    exact ne_of_tags (length_batch.trans length_cell.symm) batch_ne_cell hd

end EthLib.Cryptography.Kzg
