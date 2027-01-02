module

public import EthLib.Execution.Network.PooledDelivery
public import EthLib.Execution.Proofs.Network.Message
public import EthLib.Execution.Proofs.Network.RawTransaction

/-!
# Delivery from the bytes of a pooled reply

The pending request fixes the order and the reply supplies every byte of each checked wrapper.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.Rlp
open EthLib.Execution.Transactions

variable {setup : TrustedSetup} {fork : Fork} {item : Encoded}

/-- The bytes hold a plain transaction without blobs or a transaction with a checked sidecar. -/
def PooledItemValid (setup : TrustedSetup) (fork : Fork) (item : Encoded) : Prop :=
  ∃ bytes, transactionBytes item = .ok bytes ∧
    ((∃ tx, decodeTransaction fork bytes = .ok tx ∧ tx.type ≠ .blob ∧ tx.blobHashes = []) ∨
      ∃ w, decodeNetwork fork bytes = .ok w ∧
        0 < w.tx.blobVersionedHashes.length ∧
        (fork < .fusaka ∨ w.tx.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION) ∧
        validateNetwork setup fork w = .ok ())

/-- The item check enforces the required form and checks the sidecar from those same bytes. -/
theorem checkPooledItem_eq_ok_iff :
    checkPooledItem setup fork item = .ok () ↔ PooledItemValid setup fork item := by
  simp only [checkPooledItem, PooledItemValid, bind_ok_iff, mapError_ok_iff]
  refine exists_congr fun bytes => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨raw, read, checked⟩
    have form := (Rpc.decodeRawTransaction_eq_ok_iff _ _ _).mp read
    cases raw with
    | plain tx => exact .inl ⟨tx, form⟩
    | network w =>
      obtain ⟨bounds, valid⟩ := bind_unit_ok_iff.mp checked
      exact .inr ⟨w, form, (ensure_ok_iff.mp bounds).1, (ensure_ok_iff.mp bounds).2,
        mapError_ok_iff.mp valid⟩
  · rintro (⟨tx, h⟩ | ⟨w, read, pos, cap, valid⟩)
    · exact ⟨.plain tx, (Rpc.decodeRawTransaction_eq_ok_iff _ _ _).mpr h, rfl⟩
    · refine ⟨.network w, (Rpc.decodeRawTransaction_eq_ok_iff _ _ _).mpr read, ?_⟩
      exact bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr ⟨pos, cap⟩, mapError_ok_iff.mpr valid⟩

/-- A delivered type 6 item hashes its typed payload and carries exactly the sidecar it needs. -/
theorem PooledItemValid.frame
    -- This byte string passed the delivery check.
    {b raw : ByteArray} (valid : PooledItemValid setup fork { item := .bytes b, bytes := raw })
    -- The first byte identifies a frame transaction.
    (first : b.data[0]? = some FRAME_TX_TYPE) :
    -- A plain frame transaction has no blobs and hashes all its bytes.
    (∃ tx, decodeTransaction fork b = .ok (.frame tx) ∧ tx.blobVersionedHashes = [] ∧
      wireHash fork { item := .bytes b, bytes := raw } = keccak256 b) ∨
    -- A wrapped frame transaction has blobs and passes the full check on its own wrapper.
    ∃ w tx body, decodeNetwork fork b = .ok w ∧ w.tx = .frame tx ∧
      tx.blobVersionedHashes ≠ [] ∧ validateNetwork setup fork w = .ok () ∧
      -- Only the typed body enters the payload hash.
      tx.encode = .ok body ∧
      wireHash fork { item := .bytes b, bytes := raw } = keccak256 (typedBytes .frame body) := by
  obtain ⟨bytes, value, form⟩ := valid
  have eq : b = bytes := by
    simp only [transactionBytes] at value
    split at value <;> try contradiction
    split at value <;> try contradiction
    exact Except.ok.inj value
  subst bytes
  rcases form with ⟨tx, read, -, empty⟩ | ⟨w, read, pos, -, checked⟩
  · have isFrame := Rpc.isFrame_of_decodeTransaction read first
    cases tx with
    | frame tx => exact .inl ⟨tx, read, empty, wireHash_of_decodeTransaction_frame read⟩
    | _ => cases isFrame
  · have hw := (getElem?_zero_of_decodeNetwork read).symm.trans first
    cases carrier : w.tx with
    | blob tx => rw [carrier] at hw; cases hw
    | frame tx =>
      obtain ⟨body, enc, hash⟩ := wireHash_of_decodeNetwork_frame (bytes := raw) read carrier
      rw [carrier] at pos
      exact .inr ⟨w, tx, body, read, carrier, List.ne_nil_of_length_pos pos, checked, enc, hash⟩

/-- A checked reply delivers an ordered part of the oldest matching request. -/
theorem EthSession.checkPooledDelivery_eq_ok_iff
    -- Take the session before the reply, the reply data and the hashes returned.
    {session : EthSession} {data : ByteArray} {delivered : List Hash32} :
    -- The delivery check returns these hashes exactly under the following conditions.
    session.checkPooledDelivery setup fork data = .ok delivered ↔
      -- The peer has sent its Status on eth/69.
      session.version = .eth69 ∧ session.remoteStatus.isSome ∧
      -- The reply decodes with its original bytes.
      ∃ i items requested,
        Message.decode session.version POOLED_TRANSACTIONS_ID data =
          .ok (.pooledTransactions i items) ∧
        -- Match by request type and ID before checking any hash.
        session.pendingRequests.find? (Message.answers · (.pooledTransactions i items)) =
          some (.getPooledTransactions i requested) ∧
        -- All and only the returned hashes appear, in order, with omissions allowed.
        delivered = items.map (wireHash fork) ∧ delivered.Sublist requested ∧
        -- Each original item supplies its own transaction and any required wrapper.
        ∀ item ∈ items, encode item.item = .ok item.bytes ∧ PooledItemValid setup fork item := by
  unfold checkPooledDelivery
  rw [bind_unit_ok_iff, ensure_ok_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨response, read, rest⟩ := bind_ok_iff.mp h
    have decoded := mapError_ok_iff.mp read
    obtain ⟨active, rest⟩ := bind_unit_ok_iff.mp rest
    refine ⟨ensure_ok_iff.mp active, ?_⟩
    split at rest <;> try contradiction
    rename_i i items hresp
    split at rest <;> try contradiction
    rename_i j requested found
    have matchId := List.find?_some found
    simp only [Message.answers, beq_iff_eq] at matchId
    subst j
    obtain ⟨order, rest⟩ := bind_unit_ok_iff.mp rest
    obtain ⟨checks, result⟩ := bind_unit_ok_iff.mp rest
    cases result
    refine ⟨i, items, requested, decoded, found, rfl,
      sublist_of_checkPooled (mapError_ok_iff.mp order), ?_⟩
    intro item mem
    exact ⟨Message.encodedItemsAgree_of_decode decoded item mem,
      checkPooledItem_eq_ok_iff.mp (forM_ok_iff.mp checks item mem)⟩
  · rintro ⟨active, i, items, requested, decoded, found, rfl, order, checks⟩
    refine bind_ok_iff.mpr ⟨_, mapError_ok_iff.mpr decoded, ?_⟩
    refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr active, ?_⟩
    simp only [found]
    refine bind_unit_ok_iff.mpr ⟨mapError_ok_iff.mpr (checkPooled_eq_ok_iff.mpr order), ?_⟩
    exact bind_unit_ok_iff.mpr ⟨forM_ok_iff.mpr fun item mem =>
      checkPooledItem_eq_ok_iff.mpr (checks item mem).2, rfl⟩

end EthLib.Execution.Network
