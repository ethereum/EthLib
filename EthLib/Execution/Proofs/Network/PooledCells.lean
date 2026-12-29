module

public import EthLib.Execution.Network.PooledCells
public import EthLib.Execution.Proofs.Network.Message
public import EthLib.Execution.Proofs.Transactions.Network

/-!
# Proofs for Cells replies from pooled transactions

The hash of the signed body identifies the elided form that supplies both checks.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Serialization.Rlp
open EthLib.Execution.Transactions

/-- A decoded version 1 wrapper hashes on the wire as the signed blob transaction. -/
theorem transactionHash_of_decodeNetwork {bytes : ByteArray} {w : NetworkBlobTransaction}
    (h : decodeNetwork .fusaka bytes = .ok w) (raw : ByteArray) :
    transactionHash (.blob w.tx) = .ok (wireHash { item := .bytes bytes, bytes := raw }) := by
  unfold decodeNetwork at h
  split at h
  · exact nomatch h
  rename_i type payload hbytes
  split at h
  · obtain ⟨item, hd, hw⟩ := bind_ok_iff.mp h
    have hd := mapError_ok_iff.mp hd
    obtain ⟨ht, -⟩ := ‹type = TxType.blob.toByte ∧ _›
    subst type
    -- The first field of the wrapper is the signed body, itself a list.
    rw [← NetworkBlobTransaction.toItem_of_ofItem hw] at hd
    obtain ⟨fields, hf⟩ : ∃ fields, Codec.toItem w.tx = .list fields := ⟨_, rfl⟩
    simp only [NetworkBlobTransaction.toItem, show Fork.fusaka ≥ .fusaka by decide,
      ↓reduceIte, hf] at hd
    -- The bytes cut from that field encode the body, so its encoding cannot fail.
    obtain ⟨_, _, all⟩ := listEncodings_of_encode (Serialization.Rlp.encode_decode _ _ hd)
    cases all with
    | cons body _ =>
      rw [wireHash_networkForm hbytes hd body]
      simp only [transactionHash, encodeTransaction, Codec.encode, hf, body]
      rfl
  · exact nomatch h

/-- Each response hash has a validated wrapper in the pooled items, in response order. -/
theorem elidedForms_source
    -- The pooled items, response hashes and selected forms.
    {txs : List Encoded} {hashes : List Hash32} {forms : List NetworkBlobTransaction}
    -- The receiver found a form for every response hash.
    (h : elidedForms txs hashes = .ok forms) :
    -- There is one form per response hash.
    ∃ len : forms.length = hashes.length, ∀ (i : Nat) (hi : i < hashes.length),
      -- Its signed transaction hashes to that hash.
      transactionHash (.blob forms[i].tx) = .ok hashes[i] ∧
      -- The wrapper passes the elision check.
      validateElided forms[i] = .ok () ∧
      -- The pooled response contains the very bytes that decoded to it.
      ∃ tx ∈ txs, ∃ bytes, tx.item = .bytes bytes ∧ decodeNetwork .fusaka bytes = .ok forms[i] := by
  unfold elidedForms at h
  obtain ⟨len, each⟩ := mapM_eq_ok_iff.mp h
  refine ⟨len, fun i hi => ?_⟩
  have got := each i hi
  split at got
  · rename_i key tx found
    have eq : key = hashes[i] := by simpa using List.find?_some found
    obtain ⟨item, mem, pair⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    split at got
    · rename_i bytes hb
      obtain ⟨w, decoded, checked⟩ := bind_ok_iff.mp got
      have decoded := mapError_ok_iff.mp decoded
      obtain ⟨valid, result⟩ := bind_unit_ok_iff.mp checked
      have hw : w = forms[i] := Except.ok.inj result
      subst w
      refine ⟨?_, mapError_ok_iff.mp valid, item, mem, bytes, hb, decoded⟩
      rw [transactionHash_of_decodeNetwork decoded item.bytes, ← eq, ← hb]
    · exact nomatch got
  · exact nomatch got

namespace Message

/-- Both checks use the same elided forms in response order, even for a failed opening. -/
theorem verifyPooledCells_eq_ok_iff
    -- The setup, the two exchanges and the verdict of the batch checks.
    {setup : TrustedSetup} {poolRequest poolResponse request response : Message} {ok : Bool} :
    -- The receiver returns the verdict exactly when all the steps below hold.
    verifyPooledCells setup poolRequest poolResponse request response = .ok ok ↔
      -- The pooled exchange passes its request ID and transaction hash checks.
      checkPooledResponse poolRequest poolResponse = .ok () ∧
      -- The receiver reads the hashes, groups and bitmap from the reply.
      ∃ id hashes groups mask forms, response = .cells id hashes groups mask ∧
        -- Each returned hash selects a validated wrapper from that exchange.
        elidedForms poolResponse.encodedItems hashes = .ok forms ∧
        -- The reply answers the request with the blob counts of those signed bodies.
        checkCellsResponse (forms.map fun w => w.tx.blobVersionedHashes.length)
          request response = .ok () ∧
        -- The batch checks use those wrappers and the reply bitmap and return this verdict.
        verifyCells setup mask groups (forms.map fun w =>
          (w.commitments.map (·.bytes), w.proofs.map (·.bytes))) = .ok ok := by
  constructor
  · intro h
    unfold verifyPooledCells at h
    split at h
    · rename_i i requested requestMask j hashes groups mask
      split at h
      · exact nomatch h
      rename_i same
      obtain rfl := Decidable.not_not.mp same
      obtain ⟨header, h⟩ := bind_unit_ok_iff.mp h
      obtain ⟨pool, h⟩ := bind_unit_ok_iff.mp h
      obtain ⟨forms, source, h⟩ := bind_ok_iff.mp h
      obtain ⟨counts, proofs⟩ := bind_unit_ok_iff.mp h
      refine ⟨mapError_ok_iff.mp pool, i, hashes, groups, mask, forms, rfl, source, ?_,
        mapError_ok_iff.mp proofs⟩
      simp only [checkCellsResponse, ↓reduceIte, checkCells, bind_unit_ok_iff]
      exact ⟨mapError_ok_iff.mp header, mapError_ok_iff.mp counts⟩
    · exact nomatch h
  · rintro ⟨pool, id, hashes, groups, mask, forms, rfl, source, shape, proofs⟩
    -- A successful shape check fixes the request type and the common ID.
    obtain ⟨i, requested, requestMask, _, _, _, rfl, eq, shape⟩ :=
      checkCellsResponse_eq_ok_iff.mp shape
    cases eq
    obtain ⟨header, counts⟩ := bind_unit_ok_iff.mp shape
    simp only [verifyPooledCells, ne_eq, not_true_eq_false, ↓reduceIte, header, pool, source,
      counts, proofs, bind, Except.bind, Except.mapError]

end Message

end EthLib.Execution.Network
