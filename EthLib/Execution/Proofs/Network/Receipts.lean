module

public import EthLib.Execution.Network.Receipts
public import EthLib.Execution.Proofs.Blocks.Receipt
public import EthLib.Serialization.Proofs.Rlp.Encodings
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.List

/-!
# Proofs: the receipts of the eth protocol

A receipt reads back from its RLP item.

The receipts of a block match a root exactly when their consensus forms, in order, have that root.

From eth/70, a partial list of receipts passes the EIP-7975 checks exactly when three bounds hold.

The size of each receipt is that of its encoding, read from its slice of the list.

From eth/70, a node keeps a run of parts cut short exactly when the last list it holds passes.

With at least one part, that list needs fewer receipts than gas limits and the EIP-7975 checks.

From eth/70, the answer of a node is a prefix of its complete answer, but for a cut last list.

From eth/70, a node keeps a part that an honest server cuts short.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions (TxType)

variable {fork : Fork}

instance : LawfulCodec (WireReceipt fork) where
  ofItem_toItem r := by
    show WireReceipt.ofItem (WireReceipt.toItem r) = _
    simp_fixed_list_roundtrip WireReceipt.ofItem WireReceipt.toItem
  toItem_of_ofItem {item r} h := by
    change WireReceipt.ofItem item = .ok r at h
    unfold WireReceipt.ofItem at h
    obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
    rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨w, rfl, h1⟩ := Item.field_bind_eq_ok.mp hrest
    obtain ⟨x, rfl, h2⟩ := Item.field_bind_eq_ok.mp h1
    obtain ⟨y, rfl, h3⟩ := Item.field_bind_eq_ok.mp h2
    obtain ⟨z, rfl, h4⟩ := Item.field_bind_eq_ok.mp h3
    cases h4
    rfl

namespace WireReceipt

/-- A receipt of eth/69 comes back from its consensus form. -/
theorem ofConsensus_of_toConsensus_eq_ok {r : WireReceipt fork} {c : TxType × Receipt fork}
    (h : r.toConsensus = .ok c) : ofConsensus c = r := by
  obtain ⟨t, o, g, l⟩ := r
  unfold toConsensus at h
  split at h
  · rename_i type hType
    cases h
    simp only [ofConsensus, makeReceipt, TxType.ofByte?_eq_some_iff.mp hType]
  · cases h

/-- A receipt in consensus form can come back through eth/69.

It does so exactly when its Bloom filter is the filter of its logs. -/
theorem toConsensus_ofConsensus (t : TxType) (r : Receipt fork) :
    (ofConsensus (t, r)).toConsensus = .ok (t, r) ↔ r.bloom = logsBloom r.logs := by
  cases r
  simp [ofConsensus, toConsensus, TxType.ofByte?_toByte, makeReceipt, eq_comm]

/-- Receipts are, in order, the consensus forms of their eth/69 wire forms.

That holds when each has the Bloom filter of its logs. -/
theorem mapM_toConsensus_map_ofConsensus {receipts : List (TxType × Receipt fork)}
    (h : ∀ entry ∈ receipts, entry.2.bloom = logsBloom entry.2.logs) :
    (receipts.map ofConsensus).mapM toConsensus = .ok receipts := by
  induction receipts with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨t, r⟩ := entry
    have back := (toConsensus_ofConsensus t r).mpr (h _ List.mem_cons_self)
    have rest' := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp [List.mapM_cons, back, rest', bind, Except.bind, pure, Except.pure]

end WireReceipt

/-- From eth/69 on, a receipt reads as its consensus form, with the filter of its logs. -/
theorem consensusOfItem_toItem {version : EthVersion} (hv : version ≠ .eth68)
    (r : WireReceipt fork) :
    consensusOfItem version fork (Codec.toItem r) = r.toConsensus := by
  simp [consensusOfItem, hv, LawfulCodec.ofItem_toItem, Except.mapError, bind, Except.bind]

/-- From eth/69 on, an item reads in consensus form exactly when it holds a receipt of eth/69.

The consensus form is the type, and the receipt with the Bloom filter of its logs. -/
theorem consensusOfItem_eq_ok_iff {version : EthVersion} (hv : version ≠ .eth68) {item : Item}
    {c : TxType × Receipt fork} :
    consensusOfItem version fork item = .ok c ↔
      ∃ w : WireReceipt fork, Codec.ofItem item = .ok w ∧ w.toConsensus = .ok c := by
  cases hd : (Codec.ofItem item : Except RlpError (WireReceipt fork)) <;>
    simp [consensusOfItem, hv, hd, Except.mapError, bind, Except.bind]

/-- From eth/69 on, two items that read as one consensus form are the same item. -/
theorem eq_of_consensusOfItem_eq_ok {version : EthVersion} (hv : version ≠ .eth68) {a b : Item}
    {c : TxType × Receipt fork} (ha : consensusOfItem version fork a = .ok c)
    (hb : consensusOfItem version fork b = .ok c) : a = b := by
  obtain ⟨wa, hwa, hca⟩ := (consensusOfItem_eq_ok_iff hv).mp ha
  obtain ⟨wb, hwb, hcb⟩ := (consensusOfItem_eq_ok_iff hv).mp hb
  -- A wire receipt comes back from its consensus form, so the two receipts are one.
  obtain rfl : wa = wb := by
    rw [← WireReceipt.ofConsensus_of_toConsensus_eq_ok hca,
      ← WireReceipt.ofConsensus_of_toConsensus_eq_ok hcb]
  rw [← LawfulCodec.toItem_of_ofItem hwa, ← LawfulCodec.toItem_of_ofItem hwb]

/-- When bytes hold a receipt, they are not empty.

Its type is legacy exactly when the first byte is at least `0xc0`. -/
private theorem type_eq_legacy_iff_of_decodeReceipt {bytes : ByteArray} {type : TxType}
    {r : Receipt fork} (h : decodeReceipt fork bytes = .ok (type, r)) :
    ∃ h0 : 0 < bytes.size, (type = .legacy ↔ (0xc0 : UInt8) ≤ bytes[0]) := by
  unfold decodeReceipt at h
  split at h
  · rename_i h0
    refine ⟨h0, ?_⟩
    dsimp only at h
    split at h
    · rename_i hHigh
      cases hd : (Codec.decode bytes : Except RlpError (Receipt fork)) with
      | error e => simp [hd, Functor.map, Except.map, Except.mapError] at h
      | ok r' =>
        simp only [hd, Functor.map, Except.map, Except.mapError, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hHigh]
    · rename_i hLow
      split at h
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
            simp [hLow, hLe.1]
        · cases h
      · cases h
  · cases h

/-- The first byte of a nonempty byte string is the head of its list of bytes. -/
private theorem head?_toList {bytes : ByteArray} (h0 : 0 < bytes.size) :
    bytes.data.toList.head? = some bytes[0] := by
  rcases bytes with ⟨⟨l⟩⟩
  cases l with
  | nil => exact absurd h0 (Nat.lt_irrefl 0)
  | cons x xs => rfl

/-- On eth/68, an item reads as a receipt in consensus form in exactly one of two ways.

A list reads as the receipt of a legacy transaction.

A byte string reads as the bytes of a receipt whose type is not legacy.

So a legacy receipt sent as a byte string does not read. -/
theorem consensusOfItem_eth68_eq_ok_iff {item : Item} {type : TxType} {r : Receipt fork} :
    consensusOfItem .eth68 fork item = .ok (type, r) ↔
      (∃ items, item = .list items ∧ type = .legacy ∧ Codec.ofItem item = .ok r) ∨
        ∃ bytes, item = .bytes bytes ∧ type ≠ .legacy ∧
          decodeReceipt fork bytes = .ok (type, r) := by
  cases item with
  | list items =>
    cases hd : (Codec.ofItem (.list items) : Except RlpError (Receipt fork)) <;>
      simp [consensusOfItem, hd, Functor.map, Except.map, Except.mapError, eq_comm, and_comm]
  | bytes b =>
    simp only [consensusOfItem, ↓reduceIte, reduceCtorEq, false_and, exists_false, false_or,
      Item.bytes.injEq, exists_eq_left']
    constructor
    · intro h
      split at h
      · rename_i hLow
        obtain ⟨h0, hiff⟩ := type_eq_legacy_iff_of_decodeReceipt h
        rw [head?_toList h0] at hLow
        simp only [Option.all_some, decide_eq_true_eq] at hLow
        exact ⟨fun hz => absurd (hiff.mp hz) (UInt8.not_le.mpr hLow), h⟩
      · cases h
    · rintro ⟨hne, h⟩
      obtain ⟨h0, hiff⟩ := type_eq_legacy_iff_of_decodeReceipt h
      have hLow : b.data.toList.head?.all (· < 0xc0) = true := by
        rw [head?_toList h0]
        simpa using UInt8.not_le.mp (mt hiff.mpr hne)
      simp only [hLow, ↓reduceIte, h]

/-- The receipts of a block match a receipts root exactly when two conditions hold.

Each receipt reads as a receipt in consensus form, the one at its own position.

The receipts root of those consensus forms, in the order of the list, is that root. -/
theorem receiptsMatch_eq_true_iff {version : EthVersion} {root : Hash32} {receipts : List Item} :
    receiptsMatch version fork root receipts = true ↔
      ∃ cs : List (TxType × Receipt fork), cs.length = receipts.length ∧
        (∀ (k : Nat) (hc : k < cs.length) (hr : k < receipts.length),
          consensusOfItem version fork receipts[k] = .ok cs[k]) ∧
          receiptsRoot cs = .ok root := by
  unfold receiptsMatch
  constructor
  · intro h
    split at h
    · rename_i cs hcs
      split at h
      · rename_i root' hroot
        obtain ⟨hlen, hget⟩ := mapM_eq_ok_iff.mp hcs
        exact ⟨cs, hlen, fun k _ hr => hget k hr, by simpa using hroot.trans (by simpa using h)⟩
      · cases h
    · cases h
  · rintro ⟨cs, hlen, hget, hroot⟩
    have hcs : receipts.mapM (consensusOfItem version fork) = .ok cs :=
      mapM_eq_ok_iff.mpr ⟨hlen, fun k hk => hget k (by omega) hk⟩
    simp [hcs, hroot]

/-- Receipts that read in consensus form match a root exactly when those forms have that root. -/
theorem receiptsMatch_eq_true_iff_of_mapM {version : EthVersion} {root : Hash32}
    {receipts : List Item} {cs : List (TxType × Receipt fork)}
    (h : receipts.mapM (consensusOfItem version fork) = .ok cs) :
    receiptsMatch version fork root receipts = true ↔ receiptsRoot cs = .ok root := by
  unfold receiptsMatch
  rw [h]
  cases hr : receiptsRoot cs <;> simp [hr]

/-- A partial list that passes the checks of EIP-7975 has no more receipts than transactions.

Each receipt is within its bound, and the total is within the bound of the block. -/
theorem of_checkPartialReceipts {gasLimits : List Nat} {blockGasLimit : Nat} {sizes : List Nat}
    (h : checkPartialReceipts gasLimits blockGasLimit sizes = .ok ()) :
    sizes.length ≤ gasLimits.length ∧
      (∀ (i : Nat) (hs : i < sizes.length) (hg : i < gasLimits.length),
        sizes[i] ≤ gasLimits[i] / 8) ∧
      sizes.sum ≤ blockGasLimit / 8 := by
  unfold checkPartialReceipts at h
  by_cases hl : gasLimits.length < sizes.length
  · simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hl, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
  cases hf : ((List.range sizes.length).zip (sizes.zip gasLimits)).find?
      (fun (_, size, gas) => gas / 8 < size) with
  | some x =>
    obtain ⟨i, size, gas⟩ := x
    simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | none =>
    simp only [hf] at h
    refine ⟨by omega, fun i hs hg => ?_, ?_⟩
    · have hmem : (i, sizes[i], gasLimits[i])
          ∈ (List.range sizes.length).zip (sizes.zip gasLimits) :=
        List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
      have := List.find?_eq_none.mp hf _ hmem
      simp at this
      omega
    · by_cases ht : blockGasLimit / 8 < sizes.sum
      · simp [ht, throw, throwThe, MonadExceptOf.throw] at h
      · omega

/-- From eth/70, a partial list passes the checks of EIP-7975 exactly when three bounds hold. -/
theorem checkPartialReceipts_eq_ok_iff
    -- Take the gas limits and the sizes of the receipts: the checks read no receipt and no root.
    {gasLimits : List Nat} {blockGasLimit : Nat}
    {sizes : List Nat} :
    -- The sizes pass the checks, which apply from eth/70: before it, a peer sends every receipt.
    checkPartialReceipts gasLimits blockGasLimit sizes = .ok () ↔
      -- There are no more receipts than transactions, and the list need not be complete.
      sizes.length ≤ gasLimits.length ∧
        -- Each receipt is within the bound of its transaction, its gas limit over 8.
        (∀ (i : Nat) (hs : i < sizes.length) (hg : i < gasLimits.length),
          sizes[i] ≤ gasLimits[i] / 8) ∧
        -- All the receipts together are within the bound of the block.
        sizes.sum ≤ blockGasLimit / 8 := by
  refine ⟨of_checkPartialReceipts, fun ⟨hl, hall, ht⟩ => ?_⟩
  unfold checkPartialReceipts
  -- No indexed receipt is above the bound of its transaction.
  have hf : ((List.range sizes.length).zip (sizes.zip gasLimits)).find?
      (fun (_, size, gas) => gas / 8 < size) = none := by
    apply List.find?_eq_none.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip, List.length_range, Nat.lt_min] at hi
    simp only [List.getElem_zip, List.getElem_range, decide_eq_true_eq, Nat.not_lt]
    exact hall i hi.1 hi.2.2
  simp [Nat.not_lt.mpr hl, hf, Nat.not_lt.mpr ht, pure, Except.pure]

/-- The checks of EIP-7975 pass on every prefix of a list of sizes that passes them.

So the receipts that a node holds so far pass the checks when the whole list passes them. -/
theorem checkPartialReceipts_of_prefix {gasLimits : List Nat} {blockGasLimit : Nat}
    {sizes front : List Nat} (first : front <+: sizes)
    (h : checkPartialReceipts gasLimits blockGasLimit sizes = .ok ()) :
    checkPartialReceipts gasLimits blockGasLimit front = .ok () := by
  obtain ⟨count, each, total⟩ := checkPartialReceipts_eq_ok_iff.mp h
  obtain ⟨rest, rfl⟩ := first
  refine checkPartialReceipts_eq_ok_iff.mpr ⟨?_, fun i hs hg => ?_, ?_⟩
  -- A prefix has no more receipts than the list.
  · simp only [List.length_append] at count
    omega
  -- Each receipt of the prefix is the receipt at its place in the list.
  · have := each i (by simp only [List.length_append]; omega) hg
    rwa [List.getElem_append_left hs] at this
  -- The prefix sums to at most the sum of the list.
  · simp only [List.sum_append] at total
    omega

/-- Sizes read from encodings related to the items are the sizes of the encodings of the items. -/
private theorem map_size_iff {items : List Item} {encodings : List ByteArray} :
    List.Forall₂ (fun item e => encode item = .ok e) items encodings →
    ∀ {sizes : List Nat}, encodings.map (·.size) = sizes ↔
      List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) items sizes
  | .nil, sizes => by
    cases sizes <;> simp
    nofun
  | .cons (a := item) (b := e) hHead hRest, sizes => by
    cases sizes with
    | nil => simp only [List.map_cons, reduceCtorEq, false_iff]; nofun
    | cons n ns =>
      rw [List.map_cons, List.cons.injEq, List.forall₂_cons, map_size_iff hRest]
      -- The encoding of the head is the one that the head has.
      refine and_congr_left fun _ => ⟨fun h => ⟨e, hHead, h⟩, fun ⟨e', he', h⟩ => ?_⟩
      rwa [Except.ok.inj (hHead.symm.trans he')]

/-- The sizes of a list of receipts are the sizes of the encodings of its items, in order.

`data` must encode a list. -/
theorem receiptSizes_eq_ok_iff {data : ByteArray} {sizes : List Nat} :
    receiptSizes data = .ok sizes ↔
      ∃ items, decode data = .ok (.list items) ∧
        List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) items sizes := by
  unfold receiptSizes
  cases hd : decode data with
  | error e => simp [bind, Except.bind]
  | ok item =>
    cases item with
    | bytes b => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | list items =>
      -- The data is the encoding of the list, so it splits into the encodings of the items.
      obtain ⟨encodings, hl, hAll⟩ := listEncodings_of_encode (encode_decode data _ hd)
      simp only [bind, Except.bind, hl, pure, Except.pure, Except.ok.injEq, Item.list.injEq,
        exists_eq_left']
      exact map_size_iff hAll

/-- Two errors with one code come from one constructor. -/
theorem PartialReceiptsError.code_injective (e₁ e₂ : PartialReceiptsError)
    (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective PartialReceiptsError.code

/-! ## The receipts that a node holds in part -/

/-- A completed list that does not match the receipts root leaves nothing held of the block.

The part that the node held is dropped with the rest. -/
theorem receiveReceiptsPart_of_not_match {version : EthVersion} {fork : Fork} {root : Hash32}
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} (h : receiptsMatch version fork root ((held ++ part).map (·.1)) = false) :
    receiveReceiptsPart version fork root gasLimits blockGasLimit held firstIndex part false =
      .dropped := by
  unfold receiveReceiptsPart
  rw [List.map_append] at h
  split <;> simp_all

/-- A node completes a list exactly when its last part arrives and the whole list matches the root.

The part must continue what the node held, with the flag clear.

The list is then the part it held, followed by the new part. -/
theorem receiveReceiptsPart_eq_complete_iff {version : EthVersion} {fork : Fork} {root : Hash32}
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} {incomplete : Bool} {receipts : List Item} :
    receiveReceiptsPart version fork root gasLimits blockGasLimit held firstIndex part incomplete =
        .complete receipts ↔
      continuesHeld version held firstIndex incomplete = true ∧ incomplete = false ∧
        receipts = (held ++ part).map (·.1) ∧ receiptsMatch version fork root receipts = true := by
  unfold receiveReceiptsPart
  by_cases hc : continuesHeld version held firstIndex incomplete = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases incomplete with
    | true =>
      simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
      split
      · split <;> simp
      · simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hm : receiptsMatch version fork root ((held ++ part).map (·.1)) = true
      · simp only [hm, ↓reduceIte, ReceiptsProgress.complete.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, hm⟩
        · rintro ⟨rfl, -⟩
          rfl
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        rintro rfl
        exact hm
  · simp [hc]

/-- A node keeps a list cut short exactly when the flag is set and the checks of EIP-7975 pass. -/
theorem receiveReceiptsPart_eq_held_iff {version : EthVersion} {fork : Fork} {root : Hash32}
    -- Take the gas limits, the held receipts, the part, the kept list, its first index and flag.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part next : List (Item × Nat)}
    {firstIndex : Nat} {incomplete : Bool} :
    -- The node reads the part and keeps the list `next`.
    receiveReceiptsPart version fork root gasLimits blockGasLimit held firstIndex part incomplete =
        .held next ↔
      -- The part continues what the node held.
      continuesHeld version held firstIndex incomplete = true ∧
        -- The flag is set.
        incomplete = true ∧
        -- The list kept is what the node held, followed by the new part.
        next = held ++ part ∧
        -- It has fewer receipts than the block has transactions.
        next.length < gasLimits.length ∧
          -- Their sizes pass the checks of EIP-7975.
          checkPartialReceipts gasLimits blockGasLimit (next.map (·.2)) = .ok () := by
  unfold receiveReceiptsPart
  by_cases hc : continuesHeld version held firstIndex incomplete = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases incomplete with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
      split <;> simp
    | true =>
      simp only [↓reduceIte, true_and]
      by_cases hl : (held ++ part).length < gasLimits.length
      · simp only [hl, ↓reduceIte]
        split
        · rename_i hp
          simp only [ReceiptsProgress.held.injEq]
          constructor
          · rintro rfl
            exact ⟨rfl, hl, hp⟩
          · rintro ⟨rfl, -⟩
            rfl
        · rename_i e hp
          simp only [reduceCtorEq, false_iff, not_and]
          rintro rfl -
          rw [hp]
          simp
      · simp only [hl, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        rintro rfl h
        exact absurd h hl
  · simp [hc]

/-- The rest of a matching list, after a held first part of it, completes the list.

The request asks for the block from the index after the held part, on eth/70 or later. -/
theorem receiveReceiptsPart_rest {version : EthVersion} (hv : .eth70 ≤ version) {fork : Fork}
    {root : Hash32} {gasLimits : List Nat} {blockGasLimit : Nat} {held full : List (Item × Nat)}
    (hprefix : held <+: full) (hmatch : receiptsMatch version fork root (full.map (·.1)) = true) :
    receiveReceiptsPart version fork root gasLimits blockGasLimit held held.length
      (full.drop held.length) false = .complete (full.map (·.1)) := by
  obtain ⟨rest, rfl⟩ := hprefix
  exact receiveReceiptsPart_eq_complete_iff.mpr
    ⟨by simp [continuesHeld, hv], rfl, by simp, hmatch⟩

-- Begin adapted material from using-system's Blueprints #711.
--
-- https://github.com/MuncleUscles/pq-evm-blueprints/pull/711
--
-- SPDX-SnippetBegin
--
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
--
-- EthLib uses the CC0-1.0 option for this passage.

/-- The receipts that a node holds of a list cut short, and none once it is complete or dropped. -/
def ReceiptsProgress.held? : ReceiptsProgress → Option (List (Item × Nat))
  | .held receipts => some receipts
  | _ => none

/-- What a node holds of a block after parts of its receipts arrive, each with the flag set.

Each part is asked for from the index after the held receipts, as from eth/70.

It is none once a part leaves nothing held.

With no part, it is the held receipts, unchecked. -/
def receiveHeldParts (version : EthVersion) (fork : Fork) (root : Hash32) (gasLimits : List Nat)
    (blockGasLimit : Nat) (held : List (Item × Nat)) (parts : List (List (Item × Nat))) :
    Option (List (Item × Nat)) :=
  parts.foldlM (fun current part =>
    (receiveReceiptsPart version fork root gasLimits blockGasLimit current current.length part
      true).held?) held

/-- From eth/70, a node keeps every part cut short exactly when the last list it holds passes. -/
theorem receiveHeldParts_eq_some_iff {version : EthVersion}
    -- The version is eth/70 or later.
    (hv : .eth70 ≤ version)
    -- Take the fork, the root, the gas limits, the held receipts, the last list held and the parts.
    {fork : Fork}
    {root : Hash32} {gasLimits : List Nat} {blockGasLimit : Nat}
    {held retained : List (Item × Nat)} {parts : List (List (Item × Nat))} :
    -- The node reads each part with the flag set, and holds `retained` at the end.
    receiveHeldParts version fork root gasLimits blockGasLimit held parts = some retained ↔
      -- That list is the held receipts followed by every part.
      retained = held ++ parts.flatten ∧
        -- With no part, the held receipts are kept unchecked.
        (parts = [] ∨
          -- Otherwise the list has fewer receipts than gas limits.
          retained.length < gasLimits.length ∧
          -- And its sizes pass the checks of EIP-7975.
          checkPartialReceipts gasLimits blockGasLimit (retained.map (·.2)) = .ok ()) := by
  -- One part is kept exactly when the held list grows by it and still passes.
  have keeps {current part next : List (Item × Nat)} :
      (receiveReceiptsPart version fork root gasLimits blockGasLimit current current.length part
          true).held? = some next ↔
        next = current ++ part ∧ next.length < gasLimits.length ∧
          checkPartialReceipts gasLimits blockGasLimit (next.map (·.2)) = .ok () := by
    have kept (progress : ReceiptsProgress) :
        progress.held? = some next ↔ progress = .held next := by
      cases progress <;> simp [ReceiptsProgress.held?, eq_comm]
    rw [kept, receiveReceiptsPart_eq_held_iff]
    simp [continuesHeld, hv]
  unfold receiveHeldParts
  induction parts generalizing held retained with
  | nil => simp [eq_comm]
  | cons part rest ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, keeps, ih,
      List.flatten_cons, List.cons_ne_nil, false_or]
    constructor
    · rintro ⟨middle, ⟨rfl, count, checked⟩, joined, last⟩
      refine ⟨by simpa only [List.append_assoc] using joined, ?_⟩
      rcases last with rfl | checkedLast
      · simpa only [List.flatten_nil, List.append_nil, joined] using And.intro count checked
      · exact checkedLast
    · rintro ⟨rfl, count, checked⟩
      refine ⟨held ++ part, ⟨rfl, ?_, ?_⟩, (List.append_assoc _ _ _).symm,
        Or.inr ⟨count, checked⟩⟩
      · simp only [List.length_append] at count ⊢
        omega
      · apply checkPartialReceipts_of_prefix (List.prefix_append _ (rest.flatten.map (·.2)))
        simpa only [List.append_assoc, List.map_append] using checked

-- SPDX-SnippetEnd
--
-- End adapted material from Blueprints #711.

/-! ## The answer of a node -/

/-- The complete answer holds no list from the first block that the node does not have. -/
theorem length_serveReceipts_le {stored : Hash32 → Option (List Item)} {firstIndex : Nat}
    {hashes : List Hash32} {i : Nat} (hi : i < hashes.length) (hnone : stored hashes[i] = none) :
    (serveReceipts stored firstIndex hashes).length ≤ i := by
  induction hashes generalizing firstIndex i with
  | nil => simp at hi
  | cons hash hashes ih =>
    cases i with
    | zero => simp_all [serveReceipts]
    | succ i =>
      simp only [serveReceipts]
      cases stored hash with
      | none => simp
      | some full =>
        simp only [List.length_cons, Nat.add_le_add_iff_right]
        exact ih (by simpa using hi) (by simpa using hnone)

/-- With the flag clear, a passing eth/70 answer is exactly a prefix of the complete answer. -/
theorem servesReceiptsFrom_false_iff {stored : Hash32 → Option (List Item)} {firstIndex : Nat}
    {hashes : List Hash32} {lists : List (List Item)} :
    servesReceiptsFrom stored false firstIndex hashes lists = true ↔
      lists <+: serveReceipts stored firstIndex hashes := by
  induction lists generalizing firstIndex hashes with
  | nil => simp [servesReceiptsFrom]
  | cons list lists ih =>
    cases hashes with
    | nil => simp [servesReceiptsFrom, serveReceipts]
    | cons hash hashes =>
      simp only [servesReceiptsFrom, serveReceipts]
      cases stored hash with
      | none => simp
      | some full => simp [ih, List.cons_prefix_cons]

/-- With the flag set, a passing eth/70 answer is exactly a prefix of the complete answer.

Its last list is the exception: it misses a non-empty tail of the list at its place. -/
theorem servesReceiptsFrom_true_iff {stored : Hash32 → Option (List Item)} {firstIndex : Nat}
    {hashes : List Hash32} {lists : List (List Item)} :
    servesReceiptsFrom stored true firstIndex hashes lists = true ↔
      ∃ (before : List (List Item)) (last missing : List Item),
        lists = before ++ [last] ∧ missing ≠ [] ∧
          before ++ [last ++ missing] <+: serveReceipts stored firstIndex hashes := by
  induction lists generalizing firstIndex hashes with
  | nil => simp [servesReceiptsFrom]
  | cons list lists ih =>
    cases hashes with
    | nil => simp [servesReceiptsFrom, serveReceipts]
    | cons hash hashes =>
      simp only [servesReceiptsFrom, serveReceipts]
      cases stored hash with
      | none => simp
      | some full =>
        cases lists with
        | nil =>
          simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
            List.isPrefixOf_iff_prefix, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨missing, hm⟩, hlt⟩
            refine ⟨[], list, missing, rfl, ?_, ?_⟩
            · rintro rfl
              simp_all
            · simp [hm]
          · rintro ⟨before, last, missing, hl, hne, hp⟩
            obtain ⟨rfl, rfl⟩ : before = [] ∧ list = last := by
              cases before with
              | nil => simpa using hl
              | cons b bs => simp at hl
            have hd : list ++ missing = List.drop firstIndex full := by
              simpa [List.cons_prefix_cons] using hp
            refine ⟨⟨missing, hd⟩, ?_⟩
            rw [← hd, List.length_append]
            have := List.length_pos_iff.mpr hne
            omega
        | cons next lists =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, decide_eq_true_eq, ih]
          constructor
          · rintro ⟨rfl, before, last, missing, hl, hne, hp⟩
            refine ⟨List.drop firstIndex full :: before, last, missing, by simp [hl], hne, ?_⟩
            simpa [List.cons_prefix_cons] using hp
          · rintro ⟨before, last, missing, hl, hne, hp⟩
            cases before with
            | nil => simp at hl
            | cons b before =>
              simp only [List.cons_append, List.cons.injEq] at hl
              obtain ⟨rfl, hl⟩ := hl
              simp only [List.cons_append, List.cons_prefix_cons] at hp
              exact ⟨hp.1, before, last, missing, hl, hne, hp.2⟩

/-- The complete answer for the first `n` requested blocks is the first `n` lists of the answer. -/
theorem serveReceipts_take {stored : Hash32 → Option (List Item)} {firstIndex : Nat}
    {hashes : List Hash32} {n : Nat} :
    serveReceipts stored firstIndex (hashes.take n) =
      (serveReceipts stored firstIndex hashes).take n := by
  induction hashes generalizing firstIndex n with
  | nil => simp [serveReceipts]
  | cons hash hashes ih =>
    cases n with
    | zero => simp [serveReceipts]
    | succ n =>
      simp only [List.take_succ_cons, serveReceipts]
      cases stored hash with
      | none => simp
      | some full => simp [ih]

/-- With the flag set, a passing eth/70 answer cuts the last list of the complete answer.

The complete answer for the blocks it covers holds that last list whole, and the lists before it.
-/
theorem serveReceipts_take_of_servesReceiptsFrom {stored : Hash32 → Option (List Item)}
    {firstIndex : Nat} {hashes : List Hash32} {lists : List (List Item)}
    (h : servesReceiptsFrom stored true firstIndex hashes lists = true) :
    ∃ (before : List (List Item)) (last missing : List Item),
      lists = before ++ [last] ∧ missing ≠ [] ∧
        serveReceipts stored firstIndex (hashes.take lists.length) =
          before ++ [last ++ missing] := by
  obtain ⟨before, last, missing, rfl, hne, ⟨rest, hp⟩⟩ := servesReceiptsFrom_true_iff.mp h
  refine ⟨before, last, missing, rfl, hne, ?_⟩
  rw [serveReceipts_take, ← hp]
  exact List.take_left' (by simp)

/-- A version from eth/70 on is not before eth/70. -/
private theorem not_lt_eth70 {version : EthVersion} (hv : .eth70 ≤ version) :
    ¬version < .eth70 := by
  cases version <;> revert hv <;> decide

/-- Before eth/70, an answer passes exactly when it keeps some lists of the blocks the node has.

Each list is complete, and in EthLib's reading the lists keep the order of the request.

The first index and the flag have no effect. -/
theorem servesReceipts_of_lt {version : EthVersion} (hv : version < .eth70)
    {stored : Hash32 → Option (List Item)} {firstIndex : Nat} {hashes : List Hash32}
    {lastIncomplete : Bool} {lists : List (List Item)} :
    servesReceipts version stored firstIndex hashes lastIncomplete lists = true ↔
      lists.Sublist (hashes.filterMap stored) := by
  simp [servesReceipts, hv]

/-- From eth/70 with the flag clear, a passing answer is exactly a prefix of the complete answer. -/
theorem servesReceipts_false_iff {version : EthVersion} (hv : .eth70 ≤ version)
    {stored : Hash32 → Option (List Item)} {firstIndex : Nat} {hashes : List Hash32}
    {lists : List (List Item)} :
    servesReceipts version stored firstIndex hashes false lists = true ↔
      lists <+: serveReceipts stored firstIndex hashes := by
  simp only [servesReceipts, not_lt_eth70 hv, ↓reduceIte]
  exact servesReceiptsFrom_false_iff

/-- From eth/70 with the flag set, a passing answer is exactly a prefix of the complete answer.

Its last list is the exception: it misses a non-empty tail of the list at its place. -/
theorem servesReceipts_true_iff {version : EthVersion} (hv : .eth70 ≤ version)
    {stored : Hash32 → Option (List Item)} {firstIndex : Nat} {hashes : List Hash32}
    {lists : List (List Item)} :
    servesReceipts version stored firstIndex hashes true lists = true ↔
      ∃ (before : List (List Item)) (last missing : List Item),
        lists = before ++ [last] ∧ missing ≠ [] ∧
          before ++ [last ++ missing] <+: serveReceipts stored firstIndex hashes := by
  simp only [servesReceipts, not_lt_eth70 hv, ↓reduceIte]
  exact servesReceiptsFrom_true_iff

/-- From eth/70, an answer does not go past a requested block that the node does not have. -/
theorem length_le_of_servesReceipts {version : EthVersion} (hv : .eth70 ≤ version)
    {stored : Hash32 → Option (List Item)} {firstIndex : Nat} {hashes : List Hash32}
    {lastIncomplete : Bool} {lists : List (List Item)}
    (h : servesReceipts version stored firstIndex hashes lastIncomplete lists = true)
    {i : Nat} (hi : i < hashes.length) (hnone : stored hashes[i] = none) : lists.length ≤ i := by
  have hle := length_serveReceipts_le (firstIndex := firstIndex) hi hnone
  simp only [servesReceipts, not_lt_eth70 hv, ↓reduceIte] at h
  cases lastIncomplete with
  | false => exact Nat.le_trans (servesReceiptsFrom_false_iff.mp h).length_le hle
  | true =>
    obtain ⟨before, last, missing, rfl, -, hp⟩ := servesReceiptsFrom_true_iff.mp h
    have := hp.length_le
    simp only [List.length_append, List.length_singleton] at this ⊢
    omega

/-- The complete answer passes at every version, with no first receipt to skip before eth/70. -/
theorem servesReceipts_serveReceipts (version : EthVersion)
    (stored : Hash32 → Option (List Item)) (firstIndex : Nat) (hashes : List Hash32) :
    servesReceipts version stored firstIndex hashes false
      (serveReceipts stored (if version < .eth70 then 0 else firstIndex) hashes) = true := by
  by_cases hv : version < .eth70
  · simp only [servesReceipts, hv, ↓reduceIte, List.isSublist_iff_sublist]
    exact sublist_filterMap
  · simp only [servesReceipts, hv, ↓reduceIte]
    exact servesReceiptsFrom_false_iff.mpr (List.prefix_refl _)
where
  /-- The complete answer from receipt 0 keeps the lists of some requested blocks, in order. -/
  sublist_filterMap {hashes : List Hash32} :
      (serveReceipts stored 0 hashes).Sublist (hashes.filterMap stored) := by
    induction hashes with
    | nil => simp [serveReceipts]
    | cons hash hashes ih =>
      simp only [serveReceipts, List.filterMap_cons]
      cases stored hash with
      | none => simp
      | some full => simpa using ih

/-- A block that the node does not have, then one that it has.

On eth/69 the answer may skip the first block; on eth/70 it does not follow the rule. -/
theorem servesReceipts_skip {stored : Hash32 → Option (List Item)} {missing present : Hash32}
    {receipts : List Item} (hmissing : stored missing = none)
    (hpresent : stored present = some receipts) :
    servesReceipts .eth69 stored 0 [missing, present] false [receipts] = true ∧
      servesReceipts .eth70 stored 0 [missing, present] false [receipts] = false := by
  simp [servesReceipts, servesReceiptsFrom, List.filterMap, hmissing, hpresent,
    show EthVersion.eth69 < .eth70 by decide, show ¬EthVersion.eth70 < .eth70 by decide]

/-- From eth/70, the first list starts at the first index of the request.

A block holds two receipts, and the request starts at the second one. -/
theorem servesReceipts_firstIndex {stored : Hash32 → Option (List Item)} {hash : Hash32}
    {first second : Item} (h : stored hash = some [first, second]) :
    servesReceipts .eth70 stored 1 [hash] false [[second]] = true ∧
      servesReceipts .eth70 stored 1 [hash] false [[first, second]] = false := by
  simp [servesReceipts, servesReceiptsFrom, h, show ¬EthVersion.eth70 < .eth70 by decide]

/-- From eth/70, with the flag set, the last list is cut short, and a whole list fails. -/
theorem servesReceipts_lastIncomplete {stored : Hash32 → Option (List Item)} {hash : Hash32}
    {first second : Item} (h : stored hash = some [first, second]) :
    servesReceipts .eth70 stored 0 [hash] true [[first]] = true ∧
      servesReceipts .eth70 stored 0 [hash] true [[first, second]] = false := by
  simp [servesReceipts, servesReceiptsFrom, h, List.isPrefixOf,
    show ¬EthVersion.eth70 < .eth70 by decide]

/-- From eth/70, one flagged list answers a nonempty request exactly when it cuts the first block.

It is then a proper prefix of the stored list of that block, read from the first index on.

It may be empty, the cut tail may not, and the later blocks need not be known.

The rule on the lists says nothing of the 10 MiB limit of a whole message. -/
theorem servesReceipts_cons_cut_iff {version : EthVersion} (hv : .eth70 ≤ version)
    {stored : Hash32 → Option (List Item)} {firstIndex : Nat} {hash : Hash32}
    {rest : List Hash32} {part : List Item} :
    servesReceipts version stored firstIndex (hash :: rest) true [part] = true ↔
      ∃ full missing, stored hash = some full ∧ part ++ missing = full.drop firstIndex ∧
        missing ≠ [] := by
  rw [servesReceipts_true_iff hv]
  constructor
  · rintro ⟨before, last, missing, lists, nonempty, answered⟩
    -- The answer has one list, the part.
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp (show [] ++ [part] = _ from lists)
    cases h : stored hash with
    | none =>
      simp only [List.nil_append, serveReceipts, h, List.prefix_nil, List.cons_ne_nil] at answered
    | some full =>
      simp only [List.nil_append, serveReceipts, h, List.cons_prefix_cons] at answered
      exact ⟨full, missing, rfl, answered.1, nonempty⟩
  · rintro ⟨full, missing, h, whole, nonempty⟩
    refine ⟨[], part, missing, rfl, nonempty, ?_⟩
    simp only [List.nil_append, serveReceipts, h, whole, List.cons_prefix_cons, true_and]
    exact List.nil_prefix

/-! ## A part cut short by an honest server -/

/-- Receipts that start a list, each with the size of its encoding, carry the first sizes. -/
private theorem map_snd_prefix {full : List Item} {sizes : List Nat}
    (sized : List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) full sizes) :
    ∀ {pairs : List (Item × Nat)}, (∀ p ∈ pairs, ∃ e, encode p.1 = .ok e ∧ e.size = p.2) →
      pairs.map (·.1) <+: full → pairs.map (·.2) <+: sizes := by
  induction sized with
  | nil =>
    intro pairs _ items
    obtain rfl : pairs = [] := by simpa using List.eq_nil_of_prefix_nil items
    exact List.nil_prefix
  | cons head _ ih =>
    intro pairs each items
    cases pairs with
    | nil => exact List.nil_prefix
    | cons p ps =>
      simp only [List.map_cons, List.cons_prefix_cons] at items
      obtain ⟨rfl, items⟩ := items
      -- The size of the first receipt is that of its encoding, the size at its place.
      obtain ⟨e, encoded, size⟩ := each p (by simp)
      obtain ⟨e', encoded', size'⟩ := head
      obtain rfl := Except.ok.inj (encoded.symm.trans encoded')
      simp only [List.map_cons, List.cons_prefix_cons, ← size, size', true_and]
      exact ih (fun q mem => each q (by simp [mem])) items

/-- From eth/70, a node keeps its held receipts and one list cutting its first requested block. -/
theorem receiveReceiptsPart_held_of_servesReceipts {version : EthVersion}
    -- The version is eth/70 or later.
    (hv : .eth70 ≤ version)
    -- Take the fork, the root, the gas limits, the stored lists, the request and the receipts.
    {fork : Fork} {root : Hash32} {gasLimits : List Nat} {blockGasLimit : Nat}
    {stored : Hash32 → Option (List Item)} {hash : Hash32} {rest : List Hash32} {full : List Item}
    {sizes : List Nat} {held part : List (Item × Nat)}
    -- The server holds the complete list of the block.
    (hstored : stored hash = some full)
    -- The sizes are those of the encodings of the complete list.
    (sized : List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) full sizes)
    -- Assumed: those sizes pass the checks of EIP-7975.
    (checked : checkPartialReceipts gasLimits blockGasLimit sizes = .ok ())
    -- The node holds the first receipts of that list.
    (heldItems : held.map (·.1) <+: full)
    -- Each held receipt comes with the size of its encoding.
    (heldSized : ∀ p ∈ held, ∃ e, encode p.1 = .ok e ∧ e.size = p.2)
    -- Each receipt of the part comes with the size of its encoding, as the answer gives it.
    (partSized : ∀ p ∈ part, ∃ e, encode p.1 = .ok e ∧ e.size = p.2)
    -- By the rule, one flagged list answers a nonempty request whose first index is the held count.
    (served : servesReceipts version stored held.length (hash :: rest) true
      [part.map (·.1)] = true) :
    -- The node keeps the held receipts followed by the part, with no completion and no root check.
    receiveReceiptsPart version fork root gasLimits blockGasLimit held held.length part true =
      .held (held ++ part) := by
  -- The part followed by a nonempty missing tail is the list after the held receipts.
  obtain ⟨full', missing, stored', after, nonempty⟩ :=
    (servesReceipts_cons_cut_iff hv).mp served
  obtain rfl := Option.some.inj (hstored.symm.trans stored')
  obtain ⟨tail, whole⟩ := heldItems
  have whole' : (held ++ part).map (·.1) ++ missing = full := by
    rw [List.map_append, List.append_assoc, after, ← whole]
    simp
  -- The held receipts followed by the part start the list, so their sizes pass the checks.
  have front := map_snd_prefix sized
    (fun p mem => (List.mem_append.mp mem).elim (heldSized p) (partSized p)) ⟨missing, whole'⟩
  -- The tail is not empty, so the list kept has fewer receipts than the block has transactions.
  have count := (checkPartialReceipts_eq_ok_iff.mp checked).1
  have lengths := congrArg List.length whole'
  rw [List.length_append, List.length_map] at lengths
  rw [← EthLib.Base.length_eq_of_forall₂ sized] at count
  have := List.length_pos_iff.mpr nonempty
  exact receiveReceiptsPart_eq_held_iff.mpr ⟨by simp [continuesHeld, hv], rfl, rfl, by omega,
    checkPartialReceipts_of_prefix front checked⟩

/-- From eth/70, with the flag set and an earlier list, the last list is a proper prefix.

It is a proper prefix of the stored list of the block at its place in the request.

The request may name more blocks after it. -/
theorem exists_stored_of_servesReceipts_last {version : EthVersion} (hv : .eth70 ≤ version)
    {stored : Hash32 → Option (List Item)} {firstIndex : Nat} {hashes : List Hash32}
    {before : List (List Item)} {part : List Item} (hbefore : before ≠ [])
    (served : servesReceipts version stored firstIndex hashes true (before ++ [part]) = true) :
    ∃ hash missing, hashes[before.length]? = some hash ∧
      stored hash = some (part ++ missing) ∧ missing ≠ [] := by
  obtain ⟨_, _, missing, lists, nonempty, answered⟩ := (servesReceipts_true_iff hv).mp served
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp lists
  -- Only the first block starts at the requested index (EIP-7975, Specification).
  --
  -- The lists after the first are whole, as the section Receipts (0x10) asks.
  --
  -- The invariant: once the cut list is the first one left, the index is 0.
  have start : before = [] → firstIndex = 0 := fun h => absurd h hbefore
  clear served lists hbefore
  induction hashes generalizing before firstIndex with
  | nil => simp [serveReceipts] at answered
  | cons hash hashes ih =>
    cases h : stored hash with
    | none => simp [serveReceipts, h] at answered
    | some full =>
      cases before with
      | nil =>
        have whole : part ++ missing = full := by
          simpa [serveReceipts, h, start rfl] using answered
        exact ⟨hash, missing, rfl, by rw [whole, h], nonempty⟩
      | cons list before =>
        -- Skip one earlier list and its hash together, resetting the index to 0.
        simp only [serveReceipts, h, List.cons_append, List.cons_prefix_cons] at answered
        exact ih answered.2 (fun _ => rfl)

/-- From eth/70, a node keeps the last list that a passing answer for several blocks cuts short. -/
theorem receiveReceiptsPart_held_of_servesReceipts_last {version : EthVersion}
    -- The version is eth/70 or later.
    (hv : .eth70 ≤ version)
    -- Take the fork, the root, the gas limits, the stored lists, the request and the receipts.
    {fork : Fork} {root : Hash32} {gasLimits : List Nat}
    {blockGasLimit : Nat} {stored : Hash32 → Option (List Item)} {firstIndex : Nat}
    {hashes : List Hash32} {before : List (List Item)} {part : List (Item × Nat)}
    {full : List Item} {sizes : List Nat}
    -- At least one list precedes the last one.
    (hbefore : before ≠ [])
    -- The server holds the complete list of the block at the place of the last list.
    (hstored : hashes[before.length]?.bind stored = some full)
    -- The sizes are those of the encodings of the complete list.
    (sized : List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) full sizes)
    -- Assumed: those sizes pass the checks of EIP-7975.
    (checked : checkPartialReceipts gasLimits blockGasLimit sizes = .ok ())
    -- Each receipt of the part comes with the size of its encoding, as the answer gives it.
    (partSized : ∀ p ∈ part, ∃ e, encode p.1 = .ok e ∧ e.size = p.2)
    -- The server answers by the rule, with the flag set.
    (served : servesReceipts version stored firstIndex hashes true
      (before ++ [part.map (·.1)]) = true) :
    -- Starting at receipt 0 with nothing held, whatever the first index, the node keeps the part.
    receiveReceiptsPart version fork root gasLimits blockGasLimit [] 0 part true = .held part := by
  obtain ⟨hash, missing, hhash, whole, nonempty⟩ :=
    exists_stored_of_servesReceipts_last hv hbefore served
  rw [hhash, Option.bind_some] at hstored
  -- The same part answers a request for just this block from receipt 0.
  have one : servesReceipts version stored 0 [hash] true [part.map (·.1)] = true :=
    (servesReceipts_cons_cut_iff hv).mpr ⟨_, missing, whole, by rw [List.drop_zero], nonempty⟩
  exact receiveReceiptsPart_held_of_servesReceipts hv (held := [])
    hstored sized checked List.nil_prefix (by simp) partSized one

/-- Splitting keeps the order and stops where the next item would overflow the answer. -/
theorem splitReceiptPrefix_spec {α : Type} {tooLarge : List α → Bool} {before rest : List α}
    -- The initial prefix fits or is empty.
    (small : before = [] ∨ tooLarge before = false)
    -- The full extension would overflow.
    (large : tooLarge (before ++ rest) = true) :
    -- Keep the prefix on the left and the remaining items on the right.
    let (left, right) := splitReceiptPrefix tooLarge before rest
    -- The two parts recover all the items.
    before ++ rest = left ++ right ∧
    -- The prefix returned is empty or fits.
    (left = [] ∨ tooLarge left = false) ∧
    -- With items to add, the first one left out would exceed the limit.
    (rest ≠ [] → ∃ x xs, right = x :: xs ∧ tooLarge (left ++ [x]) = true) := by
  induction before, rest using splitReceiptPrefix.induct tooLarge with
  | case1 before rest h =>
    rw [splitReceiptPrefix, ite_eq_left h]
    refine ⟨rfl, small, ?_⟩
    match rest with
    | [] => exact fun hn => absurd rfl hn
    | [x] => exact fun _ => ⟨x, [], rfl, large⟩
    | x :: y :: xs => simp at h
  | case2 before rest h n more over left right splitEq ih =>
    rw [splitReceiptPrefix, ite_eq_right h]
    dsimp only
    rw [ite_eq_left over, splitEq]
    -- The right half stays after the items left out of the left half.
    rw [splitEq] at ih
    obtain ⟨eq, fits, next⟩ := ih small over
    have ne : rest.take n ≠ [] := by
      simp only [List.ne_nil_iff_length_pos, List.length_take, n]
      omega
    obtain ⟨x, xs, hx, overflow⟩ := next ne
    refine ⟨?_, fits, fun _ => ⟨x, xs ++ rest.drop n, ?_, overflow⟩⟩
    · rw [← List.append_assoc, ← eq, List.append_assoc, List.take_append_drop]
    · rw [hx, List.cons_append]
  | case3 before rest h n more fit ih =>
    rw [splitReceiptPrefix, ite_eq_right h]
    dsimp only
    rw [ite_eq_right fit]
    have eq : more ++ rest.drop n = before ++ rest := by
      unfold more
      rw [List.append_assoc, List.take_append_drop]
    obtain ⟨parts, fits, next⟩ := ih (.inr (Bool.eq_false_iff.mpr fit)) (eq.symm ▸ large)
    refine ⟨eq.symm.trans parts, fits, fun _ => next ?_⟩
    simp only [List.ne_nil_iff_length_pos, List.length_drop, n]
    omega

/-- After whole lists, resume at the next hash, keeping the first index only for the first hash. -/
theorem serveReceipts_drop {stored : Hash32 → Option (List Item)} {firstIndex : Nat}
    {hashes : List Hash32} {before rest : List (List Item)}
    (served : serveReceipts stored firstIndex hashes = before ++ rest) :
    serveReceipts stored (if before.isEmpty then firstIndex else 0) (hashes.drop before.length) =
      rest := by
  induction before generalizing firstIndex hashes with
  | nil => simpa using served
  | cons list before ih =>
    cases hashes with
    | nil => simp [serveReceipts] at served
    | cons hash hashes =>
      cases hs : stored hash with
      | none => simp [serveReceipts, hs] at served
      | some full =>
        simp only [serveReceipts, hs, List.cons_append, List.cons.injEq] at served
        simpa using ih served.2

/-- After a cut, the next request starts at the missing tail and keeps all later lists. -/
theorem serveReceipts_resume {stored : Hash32 → Option (List Item)} {firstIndex : Nat}
    -- The request and the lists on either side of the cut.
    {hashes : List Hash32} {before rest : List (List Item)} {part missing : List Item}
    -- The complete answer has the part followed by the missing receipts in one block.
    (served : serveReceipts stored firstIndex hashes = before ++ (part ++ missing) :: rest) :
    -- Skip only whole blocks and advance the index by exactly the part sent.
    serveReceipts stored ((if before.isEmpty then firstIndex else 0) + part.length)
      (hashes.drop before.length) = missing :: rest := by
  have h := serveReceipts_drop served
  generalize hashes.drop before.length = remaining at h ⊢
  cases remaining with
  | nil => simp [serveReceipts] at h
  | cons hash hashes =>
    cases hs : stored hash with
    | none => simp [serveReceipts, hs] at h
    | some full =>
      simp only [serveReceipts, hs, List.cons.injEq] at h ⊢
      rw [← List.drop_drop, h.1, List.drop_left]
      exact ⟨rfl, h.2⟩

/-- After an eth/70 cut, exactly one index makes nonempty continuations match the joined reply. -/
theorem servesReceipts_resume_iff
    -- The protocol version, at least eth/70, and the stored receipts by block hash.
    {version : EthVersion} (hv : .eth70 ≤ version) {stored : Hash32 → Option (List Item)}
    -- The first index, the requested hashes, the complete lists and the list cut short.
    {firstIndex : Nat} {hashes : List Hash32} {before : List (List Item)} {part : List Item}
    -- The flagged reply passes the serving rule with the cut at the last list.
    (cut : servesReceipts version stored firstIndex hashes true (before ++ [part]) = true)
    -- A candidate index for the request on the remaining hashes.
    (resumeIndex : Nat) :
    -- An empty continuation is left out: with the flag clear, it passes at every index.
    --
    -- The joined reply then fails, as its last list is cut short.
    --
    -- Each nonempty continuation passes at the candidate exactly when the joined reply passes.
    (∀ (lastIncomplete : Bool) (next : List Item) (rest : List (List Item)),
      servesReceipts version stored resumeIndex (hashes.drop before.length) lastIncomplete
          (next :: rest) = true ↔
        servesReceipts version stored firstIndex hashes lastIncomplete
          (before ++ (part ++ next) :: rest) = true) ↔
      -- The only index: the first index, or zero after a complete list, plus the part's length.
      resumeIndex = (if before.isEmpty then firstIndex else 0) + part.length := by
  simp only [servesReceipts, not_lt_eth70 hv, ↓reduceIte] at cut ⊢
  induction before generalizing firstIndex hashes with
  | nil =>
    cases hashes with
    | nil => simp [servesReceiptsFrom] at cut
    | cons hash hashes =>
      cases stored_hash : stored hash with
      | none => simp [servesReceiptsFrom, stored_hash] at cut
      | some full =>
        simp only [List.nil_append, List.length_nil, List.drop_zero, List.isEmpty_nil, ↓reduceIte]
        simp only [List.nil_append, servesReceiptsFrom, stored_hash, List.isEmpty_nil,
          Bool.and_self, ↓reduceIte, List.length_drop, Bool.and_eq_true,
          List.isPrefixOf_iff_prefix, decide_eq_true_eq] at cut
        obtain ⟨⟨tail, split⟩, shorter⟩ := cut
        have rest_eq : full.drop (firstIndex + part.length) = tail := by
          rw [← List.drop_drop, ← split, List.drop_left]
        constructor
        · intro all
          have passes := (all false tail []).mpr (by simp [servesReceiptsFrom, stored_hash, split])
          simp only [servesReceiptsFrom, stored_hash, List.isEmpty_nil, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
            decide_eq_true_eq] at passes
          have tail_length := congrArg List.length passes
          have rest_length := congrArg List.length rest_eq
          simp only [List.length_drop] at tail_length rest_length shorter
          omega
        · rintro rfl lastIncomplete next rest
          simp only [servesReceiptsFrom, stored_hash, rest_eq, ← split]
          split <;> simp [List.prefix_append_right_inj]
  | cons list before ih =>
    cases hashes with
    | nil => simp [servesReceiptsFrom] at cut
    | cons hash hashes =>
      cases stored_hash : stored hash with
      | none => simp [servesReceiptsFrom, stored_hash] at cut
      | some full =>
        simp only [List.cons_append, servesReceiptsFrom, stored_hash, Bool.and_true,
          List.isEmpty_iff, List.append_eq_nil_iff, List.cons_ne_self, and_false, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at cut
        obtain ⟨rfl, cut⟩ := cut
        simpa [servesReceiptsFrom, stored_hash] using ih cut

end EthLib.Execution.Network
