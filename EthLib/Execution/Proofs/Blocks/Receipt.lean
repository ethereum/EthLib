module

public import EthLib.Execution.Blocks.Receipt
public import EthLib.Execution.Proofs.Blocks.Bloom
public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Serialization.Proofs.Rlp.Fields
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: logs and receipts

The RLP codecs of a log, of an outcome and of a receipt are lawful at every fork.

The bytes of a receipt decode back to its transaction type and the receipt.

The receipts of a block count the gas cumulatively, so the counts never decrease.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Transactions

/-- The fields of a log read back each value they write. -/
instance : Log.fields.ReadsBack := by
  -- The fields, one per field of the structure.
  unfold Log.fields
  -- Each field has a lawful codec, so the fields read back.
  infer_instance

-- The RLP codec of a log is lawful.
instance : LawfulCodec Log where
  -- The fields rebuild the log from its projections.
  ofItem_toItem := Log.fields.ofItem_toItem
  toItem_of_ofItem h := by
    -- The item is a list of three items that the fields read completely.
    obtain ⟨items, rfl, -, hRun⟩ := Fields.ofItem_eq_ok_iff.mp h
    -- Each field took the item of its value, in order, so no item is left after the third.
    simp only [Log.fields, Fields.decoder_seq, Fields.decoder_map, Fields.decoder_field,
      FieldsDecoder.run_seq_eq_ok_iff, FieldsDecoder.run_map_eq_ok_iff,
      FieldsDecoder.run_field_eq_ok_iff] at hRun
    obtain ⟨_, _, _, ⟨_, _, _, ⟨_, ⟨_, hItems⟩, rfl⟩, ⟨_, rfl⟩, rfl⟩, ⟨_, rfl⟩, rfl⟩ := hRun
    -- So the list is the list of the items of the three fields.
    rw [FieldsDecoder.eq_map_fst_of_zipIdx_eq hItems]
    rfl

variable {fork : Fork}

-- At every fork, the RLP codec of an outcome is lawful.
instance : LawfulCodec (Outcome fork) where
  ofItem_toItem
    | .postState before root => by
      -- Before Byzantium, the decoder reads a state root.
      have h : ¬Fork.byzantium ≤ fork := Nat.not_le_of_lt before
      show Outcome.ofItem (Codec.toItem root) = _
      simp [Outcome.ofItem, h, LawfulCodec.ofItem_toItem, Functor.map, Except.map]
    | .status since succeeded => by
      show Outcome.ofItem (Codec.toItem succeeded) = _
      simp [Outcome.ofItem, since, LawfulCodec.ofItem_toItem, Functor.map, Except.map]
  toItem_of_ofItem {item o} h := by
    change Outcome.ofItem item = .ok o at h
    unfold Outcome.ofItem at h
    split at h
    · obtain ⟨b, hb, rfl⟩ := map_ok_iff.mp h
      exact LawfulCodec.toItem_of_ofItem (α := Bool) hb
    · obtain ⟨root, hRoot, rfl⟩ := map_ok_iff.mp h
      exact LawfulCodec.toItem_of_ofItem (α := Hash32) hRoot

-- At every fork, the RLP codec of a receipt is lawful.
instance : LawfulCodec (Receipt fork) where
  ofItem_toItem _ := Item.fields_bind_eq_ok.mpr
    ⟨_, rfl, rfl, by simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]⟩
  toItem_of_ofItem h := by
    obtain ⟨items, rfl, hLen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hLen, h with
    | [x0, x1, x2, x3], _, h =>
      simp only [Item.field_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨y0, rfl, y1, rfl, y2, rfl, y3, rfl, rfl⟩ := h
      rfl

/-- The bytes of a receipt are the bytes of its RLP form, or that form after its type. -/
private theorem encodeReceipt_cases {type : TxType} {r : Receipt fork} {bytes : ByteArray}
    (h : encodeReceipt type r = .ok bytes) :
    (type = .legacy ∧ Codec.encode r = .ok bytes) ∨
      (type ≠ .legacy ∧ ∃ payload, Codec.encode r = .ok payload ∧
        bytes = typedBytes type payload) := by
  cases type with
  | legacy => exact .inl ⟨rfl, h⟩
  | accessList | feeMarket | blob | setCode =>
    simp only [encodeReceipt, map_ok_iff] at h
    obtain ⟨payload, hPayload, rfl⟩ := h
    exact .inr ⟨by decide, payload, hPayload, rfl⟩

/-- The first byte of a legacy receipt is at least `0xc0`. -/
private theorem le_getElem_zero_of_encode {r : Receipt fork} {bytes : ByteArray}
    (h : Codec.encode r = .ok bytes) : ∃ h0 : 0 < bytes.size, (0xc0 : UInt8) ≤ bytes[0] := by
  obtain ⟨first, rest, hList, hFirst⟩ := encode_list_head _ _ h
  obtain ⟨h0, hEq⟩ := getElem_zero_of_toList hList
  exact ⟨h0, hEq ▸ hFirst⟩

/-- The byte of a type never starts an RLP list. -/
private theorem not_le_toByte (type : TxType) : ¬(0xc0 : UInt8) ≤ type.toByte :=
  UInt8.not_le.mpr (UInt8.lt_trans (TxType.toByte_lt_0x80 type) (by decide))

/-- The decoder gives back the type and the receipt from their bytes, at each fork with the type. -/
theorem decodeReceipt_encodeReceipt {type : TxType} {r : Receipt fork} {bytes : ByteArray}
    (h : encodeReceipt type r = .ok bytes) (hFork : type.since ≤ fork) :
    decodeReceipt fork bytes = .ok (type, r) := by
  rcases encodeReceipt_cases h with ⟨rfl, h⟩ | ⟨hl, payload, hPayload, rfl⟩
  · obtain ⟨h0, hFirst⟩ := le_getElem_zero_of_encode h
    simp [decodeReceipt, h0, hFirst, Codec.decode_encode h, Functor.map, Except.map,
      Except.mapError]
  · have h0 : 0 < (typedBytes type payload).size := by simp [size_typedBytes]
    simp [decodeReceipt, h0, typedBytes_getElem_zero, not_le_toByte, TxType.ofByte?_toByte, hl,
      hFork, extract_typedBytes, Codec.decode_encode hPayload, Functor.map, Except.map,
      Except.mapError]

/-- Two receipts with one encoding have one type and are equal.

The fork need not have the types. -/
theorem encodeReceipt_injective {type₁ type₂ : TxType} {r₁ r₂ : Receipt fork} {bytes : ByteArray}
    (h₁ : encodeReceipt type₁ r₁ = .ok bytes) (h₂ : encodeReceipt type₂ r₂ = .ok bytes) :
    type₁ = type₂ ∧ r₁ = r₂ := by
  rcases encodeReceipt_cases h₁ with ⟨rfl, e₁⟩ | ⟨ne₁, p₁, e₁, rfl⟩ <;>
    rcases encodeReceipt_cases h₂ with ⟨rfl, e₂⟩ | ⟨ne₂, p₂, e₂, hb⟩
  · exact ⟨rfl, Codec.encode_injective e₁ e₂⟩
  · -- A legacy receipt starts at least at `0xc0`, a typed one with its type below `0x80`.
    subst hb
    obtain ⟨h0, hge⟩ := le_getElem_zero_of_encode e₁
    rw [typedBytes_getElem_zero] at hge
    exact absurd hge (not_le_toByte type₂)
  · obtain ⟨h0, hge⟩ := le_getElem_zero_of_encode e₂
    rw [typedBytes_getElem_zero] at hge
    exact absurd hge (not_le_toByte type₁)
  · -- The type is the first byte and the payload is the rest.
    have htype : type₁ = type₂ := by
      have key : ∀ (a b : ByteArray) (ha : 0 < a.size) (hb : 0 < b.size), a = b → a[0] = b[0] := by
        rintro a b _ _ rfl
        rfl
      apply TxType.toByte_injective
      rw [← typedBytes_getElem_zero type₁ p₁, ← typedBytes_getElem_zero type₂ p₂]
      exact key _ _ _ _ hb
    subst htype
    have hp : p₁ = p₂ := by
      have := congrArg (fun b : ByteArray => b.extract 1 b.size) hb
      simpa only [extract_typedBytes] using this
    subst hp
    exact ⟨rfl, Codec.encode_injective e₁ e₂⟩

/-- Bytes that decode to a type and a receipt are the encoding of that receipt with that type.

So two different byte strings never decode to the same type and receipt. -/
theorem encodeReceipt_of_decodeReceipt {bytes : ByteArray} {type : TxType} {r : Receipt fork}
    (h : decodeReceipt fork bytes = .ok (type, r)) : encodeReceipt type r = .ok bytes := by
  unfold decodeReceipt at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h
    · cases hd : (Codec.decode bytes : Except RlpError (Receipt fork)) with
      | error e => simp [hd, Functor.map, Except.map, Except.mapError] at h
      | ok r' =>
        simp only [hd, Functor.map, Except.map, Except.mapError, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [encodeReceipt, Codec.encode_decode hd]
    · split at h
      · rename_i type' hType
        split at h
        · rename_i hLe
          cases hd : (Codec.decode (bytes.extract 1 bytes.size) : Except RlpError (Receipt fork))
            with
          | error e => simp [hd, Functor.map, Except.map, Except.mapError] at h
          | ok r' =>
            simp only [hd, Functor.map, Except.map, Except.mapError, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hBytes := typedBytes_getElem_extract bytes h0 (TxType.ofByte?_eq_some_iff.mp hType)
            cases type' with
            | legacy => exact absurd rfl hLe.1
            | accessList | feeMarket | blob | setCode =>
              simp [encodeReceipt, Codec.encode_decode hd, Functor.map, Except.map, hBytes]
        · cases h
      · cases h
  · cases h

/-! ## Error codes -/

section

open EthLib.Execution.Blocks
open EthLib.Serialization.Rlp

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Execution.Blocks.ReceiptError.code_injective
    (e₁ e₂ : ReceiptError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective ReceiptError.code

/-- A receipt error never has the code of an RLP error, so one Python class carries both. -/
theorem _root_.EthLib.Execution.Blocks.ReceiptError.code_ne_rlp
    (e : ReceiptError) (r : RlpError) : e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [ReceiptError.code, RlpError.code] <;> decide

end

/-! ## The receipts of a block -/

section Receipts

variable {fork : Fork}

/-- The Bloom filter of a receipt is the filter of its logs. -/
theorem bloom_makeReceipt (outcome : Outcome fork) (cumulativeGasUsed : Nat) (logs : List Log) :
    (makeReceipt outcome cumulativeGasUsed logs).bloom = logsBloom logs := rfl

/-- From Byzantium, the outcome of a transaction is whether it succeeded. -/
theorem Outcome.make_of_le {fork : Fork} (h : Fork.byzantium ≤ fork) (succeeded : Bool)
    (postStateRoot : Unit → Hash32) :
    Outcome.make fork succeeded postStateRoot = .status h succeeded := by
  simp [Outcome.make, h]

/-- Each transaction gives one receipt. -/
theorem length_makeReceiptsFrom (gasUsed : Nat) (results : List (Outcome fork × Nat × List Log)) :
    (makeReceiptsFrom gasUsed results).length = results.length := by
  induction results generalizing gasUsed with
  | nil => rfl
  | cons r rest ih => simp [makeReceiptsFrom, ih]

/-- Each receipt counts at least the gas of the block before the transactions. -/
theorem le_cumulativeGasUsed {gasUsed : Nat} {results : List (Outcome fork × Nat × List Log)}
    {r : Receipt fork} (h : r ∈ makeReceiptsFrom gasUsed results) :
    gasUsed ≤ r.cumulativeGasUsed := by
  induction results generalizing gasUsed with
  | nil => cases h
  | cons head rest ih =>
    obtain ⟨outcome, gas, logs⟩ := head
    simp only [makeReceiptsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)

/-- The cumulative gas of the receipts never decreases. -/
theorem cumulativeGasUsed_pairwise (gasUsed : Nat)
    (results : List (Outcome fork × Nat × List Log)) :
    (makeReceiptsFrom gasUsed results).Pairwise
      (fun a b => a.cumulativeGasUsed ≤ b.cumulativeGasUsed) := by
  induction results generalizing gasUsed with
  | nil => exact .nil
  | cons head rest ih =>
    obtain ⟨outcome, gas, logs⟩ := head
    exact .cons (fun _ h => le_cumulativeGasUsed h) (ih _)

/-- Receipt `i` counts the gas of the block before, plus the gas of transactions `0` to `i`.

So two receipts in a row differ by the gas of the second transaction. -/
theorem getElem_makeReceiptsFrom_cumulativeGasUsed (gasUsed : Nat)
    (results : List (Outcome fork × Nat × List Log)) (i : Nat)
    (h : i < (makeReceiptsFrom gasUsed results).length) :
    (makeReceiptsFrom gasUsed results)[i].cumulativeGasUsed =
      gasUsed + ((results.take (i + 1)).map (·.2.1)).sum := by
  induction results generalizing gasUsed i with
  | nil => simp [makeReceiptsFrom] at h
  | cons head rest ih =>
    obtain ⟨outcome, gas, logs⟩ := head
    cases i with
    | zero => simp [makeReceiptsFrom, makeReceipt]
    | succ i =>
      simp only [makeReceiptsFrom, List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      rw [ih]
      omega

/-- The last receipt counts the gas of the block before, plus the gas of every transaction. -/
theorem getLast?_makeReceiptsFrom (gasUsed : Nat) (results : List (Outcome fork × Nat × List Log)) :
    (makeReceiptsFrom gasUsed results).getLast?.map (·.cumulativeGasUsed) =
      if results = [] then none else some (gasUsed + (results.map (·.2.1)).sum) := by
  induction results generalizing gasUsed with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨outcome, gas, logs⟩ := head
    cases rest with
    | nil => simp [makeReceiptsFrom, makeReceipt]
    | cons next more =>
      have := ih (gasUsed + gas)
      simp only [makeReceiptsFrom, reduceCtorEq, ↓reduceIte, List.map_cons,
        List.sum_cons] at this ⊢
      rw [List.getLast?_cons_cons, this]
      simp only [Option.some.injEq]
      omega

/-- The receipts hold the logs of the transactions, in order. -/
theorem flatMap_logs_makeReceiptsFrom (gasUsed : Nat)
    (results : List (Outcome fork × Nat × List Log)) :
    (makeReceiptsFrom gasUsed results).flatMap (·.logs) = results.flatMap (·.2.2) := by
  induction results generalizing gasUsed with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨outcome, gas, logs⟩ := head
    simp [makeReceiptsFrom, makeReceipt, ih]

/-- The filters of some receipts combine into the filter of all their logs. -/
theorem foldr_ofLogs (receipts : List (Receipt fork)) :
    (receipts.map fun r => Bloom.ofLogs r.logs).foldr (· ||| ·) 0 =
      Bloom.ofLogs (receipts.flatMap (·.logs)) := by
  induction receipts with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.flatMap_cons, Bloom.ofLogs_append]
    rw [ih]

/-- The filters of the receipts combine into the filter of all the logs of the block. -/
theorem ofLogs_makeReceipts (results : List (Outcome fork × Nat × List Log)) :
    ((makeReceipts results).map fun r => Bloom.ofLogs r.logs).foldr (· ||| ·) 0 =
      Bloom.ofLogs (results.flatMap (·.2.2)) := by
  rw [foldr_ofLogs, makeReceipts, flatMap_logs_makeReceiptsFrom]

end Receipts

end EthLib.Execution.Blocks
