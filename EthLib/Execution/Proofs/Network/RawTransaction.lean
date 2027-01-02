module

public import EthLib.Execution.Network.RawTransaction
public import EthLib.Execution.Proofs.Transactions.Network

/-!
# Proofs about the shared transaction decoder

The raw bytes select the plain or wrapped form and determine the transaction.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Transactions

/-- A frame transaction in the form of a block has no list after its type.

Its payload starts with the chain ID, so a network form is never read in its place. -/
theorem startsWithList_of_decodeTransaction_frame {fork : Fork} {bytes : ByteArray}
    {f : FrameTransactions.FrameTransaction} (h : decodeTransaction fork bytes = .ok (.frame f)) :
    Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = false := by
  obtain ⟨he, -⟩ := encodeTransaction_of_decodeTransaction h
  simp only [encodeTransaction, map_ok_iff] at he
  obtain ⟨payload, hp, rfl⟩ := he
  have hx : ((typedBytes .frame payload).data.toList.drop 1).toArray =
      payload.data := by
    simp [typedBytes]
  unfold Network.startsWithList
  rw [hx, show (⟨payload.data⟩ : ByteArray) = payload from rfl,
    Serialization.Rlp.decode_encode _ _ hp]
  -- The chain ID comes first, and it is a byte string.
  rfl

/-- A network form of a frame transaction is a list after its type, whose first item is a list. -/
theorem startsWithList_of_decodeNetwork {fork : Fork} {bytes : ByteArray}
    {w : NetworkBlobTransaction} {f : FrameTransactions.FrameTransaction}
    (h : decodeNetwork fork bytes = .ok w) (hw : w.tx = .frame f) :
    Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true := by
  obtain ⟨rest, hd⟩ := tx_of_decodeNetwork h
  unfold Network.startsWithList
  rw [hd, hw]
  -- The payload body of a frame transaction is a list.
  rfl

/-- A transaction decoded in the form of a block with the first byte 6 is a frame transaction. -/
theorem isFrame_of_decodeTransaction {fork : Fork} {bytes : ByteArray} {tx : Transaction}
    (h : decodeTransaction fork bytes = .ok tx)
    (h6 : bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE) : tx.isFrame = true := by
  obtain ⟨h0, hLegacy, hTyped⟩ :=
    encodeTransaction_head (encodeTransaction_of_decodeTransaction h).1
  have hget : bytes.data[0]? = some bytes[0] := Array.getElem?_eq_getElem (by simpa using h0)
  rw [hget, Option.some.injEq] at h6
  -- A legacy transaction starts with a byte of at least `0xc0`, so it is not 6.
  have hne : tx.type ≠ .legacy := fun hz => by
    have := hLegacy.mp hz
    rw [h6] at this
    exact absurd this (by decide)
  have ht := hTyped hne
  rw [h6] at ht
  cases tx <;>
    simp_all [Transaction.type, Transaction.isFrame, TxType.toByte,
      FrameTransactions.FRAME_TX_TYPE]

/-- The raw form decodes to a network form exactly when the decoder of that form reads it.

It decodes to a plain form exactly when the decoder of a block reads a transaction from it.

That transaction is not a blob transaction, and it carries no blobs.
-/
theorem decodeRawTransaction_eq_ok_iff (fork : Fork) (bytes : ByteArray) (raw : RawTransaction) :
    decodeRawTransaction fork bytes = .ok raw ↔
      match raw with
      | .plain tx => decodeTransaction fork bytes = .ok tx ∧ tx.type ≠ .blob ∧ tx.blobHashes = []
      | .network w => decodeNetwork fork bytes = .ok w := by
  -- A decoded transaction is a blob transaction exactly when its first byte is 3.
  have head {tx : Transaction} (h : decodeTransaction fork bytes = .ok tx) :
      tx.type = .blob ↔ bytes.data[0]? = some 3 :=
    type_eq_blob_iff_of_encodeTransaction (encodeTransaction_of_decodeTransaction h).1
  -- Bytes that decode to a network form meet one of the two guards of the network form.
  have net {w : NetworkBlobTransaction} (h : decodeNetwork fork bytes = .ok w) :
      (bytes.data[0]? = some 3 ∧ .dencun ≤ fork) ∨
        (bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
          Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true) := by
    have h0 := getElem?_zero_of_decodeNetwork h
    have hf := hasNetworkForm_of_decodeNetwork h
    rw [hasNetworkForm_iff] at hf
    rcases hf with ⟨h3, hd3⟩ | ⟨h6, hd6⟩
    · exact .inl ⟨h0.trans (by rw [h3]), hd3⟩
    · refine .inr ⟨h0.trans (by rw [h6]), hd6, ?_⟩
      cases hw : w.tx with
      | blob tx => simp [hw, BlobCarrier.type, FrameTransactions.FRAME_TX_TYPE] at h6
      | frame tx => exact startsWithList_of_decodeNetwork h hw
  -- A decoded transaction never meets the guard of a frame transaction's network form.
  have notFrameNet {tx : Transaction} (h : decodeTransaction fork bytes = .ok tx) :
      ¬(bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
          Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true) := by
    rintro ⟨h6, -, hs⟩
    have hframe := isFrame_of_decodeTransaction h h6
    cases tx with
    | frame f => rw [startsWithList_of_decodeTransaction_frame h] at hs; cases hs
    | _ => cases hframe
  -- No network form decodes past both guards.
  have noNet (hc : ¬(bytes.data[0]? = some 3 ∧ .dencun ≤ fork))
      (hf : ¬(bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
        Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true))
      (w : NetworkBlobTransaction) :
      decodeNetwork fork bytes ≠ .ok w := fun h => (net h).elim hc hf
  unfold decodeRawTransaction
  by_cases hc : bytes.data[0]? = some 3 ∧ .dencun ≤ fork
  · -- Under the guard, a decoded block transaction starts with 3, so it is a blob transaction.
    rw [ite_eq_left hc]
    cases raw with
    | plain tx =>
      simp only [map_ok_iff, reduceCtorEq, and_false, exists_false, false_iff, not_and]
      exact fun h h3 => absurd ((head h).mpr hc.1) h3
    | network w =>
      simp only [map_ok_iff, RawTransaction.network.injEq, exists_eq_right]
  rw [ite_eq_right hc]
  by_cases hf : bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
      Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ = true
  · rw [ite_eq_left hf]
    cases raw with
    | plain tx =>
      simp only [map_ok_iff, reduceCtorEq, and_false, exists_false, false_iff, not_and]
      exact fun h => absurd hf (notFrameNet h)
    | network w =>
      simp only [map_ok_iff, RawTransaction.network.injEq, exists_eq_right]
  rw [ite_eq_right hf]
  have hn := noNet hc hf
  rcases hd : decodeTransaction fork bytes with e | tx
  · cases raw <;> simp [Except.mapError, bind, Except.bind, hn]
  ·
    have hType : tx.type ≠ .blob := fun h3 => hc ⟨(head hd).mp h3, by
      -- A blob transaction decodes only from Dencun, so the guard would have held.
      have hFork := (encodeTransaction_of_decodeTransaction hd).2
      have : tx.typeAddedAt = .dencun := by
        cases tx <;> first | rfl | simp [Transaction.type] at h3
      exact this ▸ hFork⟩
    cases raw with
    | network w =>
      simp only [hn, iff_false]
      cases tx <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw]
      split <;> simp
    | plain t =>
      simp only [Except.ok.injEq]
      cases tx with
      | blob b => exact absurd rfl hType
      | frame f =>
        by_cases hb : f.blobVersionedHashes = []
        · simp [Except.mapError, bind, Except.bind, hb, pure, Except.pure, Transaction.blobHashes,
            Transaction.type]
          rintro rfl
          simp [hb]
        · have hb' : f.blobVersionedHashes.isEmpty = false := by
            simpa [List.isEmpty_iff] using hb
          simp [Except.mapError, bind, Except.bind, hb', throw, throwThe, MonadExceptOf.throw]
          rintro rfl
          simp [Transaction.blobHashes, hb]
      | _ =>
        simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          RawTransaction.plain.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, hType, rfl⟩
        · exact fun h => h.1

end EthLib.Execution.Rpc
