module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Network.Receipts
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Transactions.LogsPaid

/-!
# Proofs: completed eth receipts and block execution

A block that passes its transition gives receipts with wire forms that complete against its root.

Each wire form meets its size bound of EIP-7975, with a cap on the block gas before Fusaka.

A completed list has their bytes, and is those items for types below `0xc0`, or names a collision.

From eth/70, parts that carry those wire forms complete them exactly when the last list held passes.

With parts before the last, it needs fewer receipts than gas limits and the EIP-7975 checks.

[EIP-7642][eth69] and [EIP-7975][eth70] give the wire forms and partial lists.

[eth69]: https://eips.ethereum.org/EIPS/eip-7642#receipts-message-changes
[eth70]: https://eips.ethereum.org/EIPS/eip-7975#specification
-/

public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Execution.Blocks EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork}

/-- A block that passes its transition gives receipts that each have a wire form from eth/69.

Those wire forms, in order, read back as the receipts. -/
theorem map_toConsensus_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork}
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result) :
    (result.output.receipts.map WireReceipt.ofConsensus).map WireReceipt.toConsensus =
      result.output.receipts := by
  obtain ⟨-, -, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, _, _, _, executed, receiptsEq⟩ := applyBody_receipts applied
  rw [receiptsEq]
  exact WireReceipt.map_toConsensus_map_ofConsensus (applyTransactions_receipts executed).1

/-- From eth/69, the wire forms of the receipts of a checked block read back as those receipts. -/
private theorem mapM_consensusOfItem_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork} {version : EthVersion} (versionOk : version ≠ .eth68)
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result) :
    ((result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem).mapM
      (consensusOfItem version fork) = .ok result.output.receipts := by
  conv => rhs; rw [← map_toConsensus_of_stateTransitionWith checked]
  rw [List.mapM_map]
  exact mapM_eq_ok_map fun r _ => consensusOfItem_toItem versionOk r

/-- From eth/69, the wire forms of the receipts of a block that passes its transition complete. -/
theorem receiveReceiptsPart_of_stateTransitionWith {chain : BlockChain}
    -- Take the block, its result and the version.
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork} {version : EthVersion}
    -- The version is eth/69 or later.
    (versionOk : version ≠ .eth68)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result)
    -- Take the gas limits, the held receipts, the last part and its first index.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat}
    -- With the flag clear, the part continues the held receipts, and before eth/70 none are held.
    (continued : continuesHeld version held firstIndex false = true)
    -- The items of the held receipts and the part are the wire forms of the receipts, in order.
    (assembled : (held ++ part).map Prod.fst =
      (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem) :
    -- The node reads the part with the flag clear, and the list completes with the wire forms.
    receiveReceiptsPart version fork block.header.receiptRoot gasLimits blockGasLimit held
      firstIndex part false =
        .complete ((result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem) :=
  receiveReceiptsPart_eq_complete_iff.mpr ⟨continued, rfl, assembled.symm,
    (receiptsMatch_eq_true_iff_of_mapM
      (mapM_consensusOfItem_of_stateTransitionWith versionOk checked)).mpr
      (receiptsRoot_of_runBody (stateTransitionWith_eq_ok.mp checked).2.2.2.1
        (stateTransitionWith_eq_ok.mp checked).2.2.2.2)⟩

-- Begin adapted material from using-system's Blueprints #711.
--
-- https://github.com/MuncleUscles/pq-evm-blueprints/pull/711
--
-- SPDX-SnippetBegin
--
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
--
-- EthLib uses the CC0-1.0 option for this passage.

/-- From eth/70, when a run of receipt parts completes for a block that passes its transition. -/
theorem receiveHeldParts_receiveReceiptsPart_iff_of_stateTransitionWith {chain : BlockChain}
    -- Take the block, its result and the version.
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork} {version : EthVersion}
    -- The version is eth/70 or later.
    (hv : .eth70 ≤ version)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result)
    -- The sizes and the gas limits are inputs, which the statement does not tie to the block.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held finalPart retained : List (Item × Nat)}
    {parts : List (List (Item × Nat))} {items : List Item}
    -- The items of the held receipts, the parts and the last part are the wire forms, in order.
    (assembled : ((held ++ parts.flatten) ++ finalPart).map Prod.fst =
      (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem) :
    -- The node keeps each part cut short, each asked from the index after the held receipts.
    (receiveHeldParts version fork block.header.receiptRoot gasLimits blockGasLimit held parts =
        some retained ∧
      -- It then reads the last part with the flag clear, and the list completes with `items`.
      receiveReceiptsPart version fork block.header.receiptRoot gasLimits blockGasLimit retained
        retained.length finalPart false = .complete items) ↔
      -- The list held before the last part is the held receipts followed by every part.
      retained = held ++ parts.flatten ∧
        -- The completed list is the wire forms of the receipts.
        items = (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem ∧
        -- With no part before the last, the held receipts are not checked.
        (parts = [] ∨
          -- Otherwise the list held has fewer receipts than gas limits.
          retained.length < gasLimits.length ∧
          -- And it passes the checks of EIP-7975.
          checkPartialReceipts gasLimits blockGasLimit (retained.map Prod.snd) = .ok ()) := by
  have versionOk : version ≠ .eth68 := by
    rintro rfl
    exact absurd hv (by decide)
  have continued : continuesHeld version (held ++ parts.flatten)
      (held ++ parts.flatten).length false = true := by
    simp [continuesHeld, hv]
  -- The last part completes the wire forms whatever the parts before it.
  have complete := receiveReceiptsPart_of_stateTransitionWith
    (gasLimits := gasLimits) (blockGasLimit := blockGasLimit) versionOk checked continued assembled
  rw [receiveHeldParts_eq_some_iff hv]
  constructor
  · rintro ⟨⟨rfl, last⟩, completed⟩
    exact ⟨rfl, ReceiptsProgress.complete.inj (completed.symm.trans complete), last⟩
  · rintro ⟨rfl, rfl, last⟩
    exact ⟨⟨rfl, last⟩, complete⟩

-- SPDX-SnippetEnd
--
-- End adapted material from Blueprints #711.

/-- A list that completes against a block that passes its transition is bound to its bytes. -/
theorem receiveReceiptsPart_bytes_of_stateTransitionWith {chain : BlockChain}
    -- Take the block, its result and the version, which may be any version.
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork} {version : EthVersion}
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result)
    -- Take the gas limits, the held receipts, the last part, the list and the receipts it reads as.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} {items : List Item} {decoded : List (UInt8 × Receipt fork)}
    -- The node reads the last part with the flag clear, and the list completes with `items`.
    (completed : receiveReceiptsPart version fork block.header.receiptRoot gasLimits
      blockGasLimit held firstIndex part false = .complete items)
    -- The list reads as the receipts `decoded`, of any types.
    (read : items.mapM (consensusOfItem version fork) = .ok decoded) :
    -- The read receipts encode to `peerBytes`.
    ∃ peerBytes blockBytes,
      decoded.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok peerBytes ∧
      -- The receipts of the block encode to `blockBytes`.
      result.output.receipts.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) =
        .ok blockBytes ∧
      -- The two lists of bytes are equal.
      (peerBytes = blockBytes ∨ ∃ pair,
        -- Or the search over them finds a Keccak-256 collision in the proofs of one index.
        findIndexedCollision keccak256 peerBytes blockBytes = some pair ∧
          -- The two nodes of the pair differ and have the same hash.
          IsCollision keccak256 pair) := by
  obtain ⟨-, -, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  have peerRoot := (receiptsMatch_eq_true_iff_of_mapM read).mp
    (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
  obtain ⟨peerBytes, peerEncoded, peerIndexed⟩ := receiptsRoot_eq_ok_iff.mp peerRoot
  obtain ⟨blockBytes, blockEncoded, blockIndexed⟩ :=
    receiptsRoot_eq_ok_iff.mp (receiptsRoot_of_runBody bodyOk checksOk)
  exact ⟨peerBytes, blockBytes, peerEncoded, blockEncoded,
    indexedRoot_binding peerIndexed blockIndexed⟩

/-- From eth/69, a list that completes against a block passing its transition is bound to it. -/
theorem receiveReceiptsPart_binding_of_stateTransitionWith {chain : BlockChain}
    -- Take the block, its result and the version.
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork} {version : EthVersion}
    -- The version is eth/69 or later.
    (versionOk : version ≠ .eth68)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result)
    -- Take the gas limits, the held receipts, the last part, the list and the receipts it reads as.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} {items : List Item} {decoded : List (UInt8 × Receipt fork)}
    -- The node reads the last part with the flag clear, and the list completes with `items`.
    (completed : receiveReceiptsPart version fork block.header.receiptRoot gasLimits
      blockGasLimit held firstIndex part false = .complete items)
    -- The list reads as the receipts `decoded`.
    (read : items.mapM (consensusOfItem version fork) = .ok decoded)
    -- Each type read is below `0xc0`, as the binding of the receipts root asks.
    (types : ∀ entry ∈ decoded, entry.1 < 0xc0) :
    -- The list is the wire forms of the receipts of the block.
    (items = (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem ∧
        -- And it reads as those receipts.
        decoded = result.output.receipts) ∨
      -- Or the read receipts encode to `peerBytes`.
      ∃ peerBytes blockBytes pair,
        decoded.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok peerBytes ∧
        -- The receipts of the block encode to `blockBytes`.
        result.output.receipts.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) =
          .ok blockBytes ∧
        -- The search over those bytes finds a Keccak-256 collision in the proofs of one index.
        findIndexedCollision keccak256 peerBytes blockBytes = some pair ∧
          -- The two nodes of the pair differ and have the same hash.
          IsCollision keccak256 pair := by
  obtain ⟨-, -, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  have wireRead := mapM_consensusOfItem_of_stateTransitionWith versionOk checked
  have peerRoot := (receiptsMatch_eq_true_iff_of_mapM read).mp
    (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
  -- The receipts of the block have types below `0xc0`, as those of the list must.
  have blockTypes : ∀ entry ∈ result.output.receipts, entry.1 < 0xc0 := by
    obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
    obtain ⟨_, _, _, _, _, executed, receiptsEq⟩ := applyBody_receipts applied
    rw [receiptsEq]
    exact applyTransactions_receipts_type_lt executed
  rcases receiptsRoot_binding types blockTypes peerRoot (receiptsRoot_of_runBody bodyOk checksOk)
    with rfl | collision
  -- Two lists of items that read as the same receipts are the same list.
  · exact .inl ⟨mapM_ok_injective
      (fun _ _ _ _ _ ha hb => eq_of_consensusOfItem_eq_ok versionOk ha hb) read wireRead, rfl⟩
  · exact .inr collision

/-! ## The sizes of the wire forms -/

/-- Logs that join their encodings take at most the sum of their weights of eight in bytes. -/
private theorem joinEncodings_logs_size_le :
    (logs : List Log) → (payload : ByteArray) →
    joinEncodings (logs.map Codec.toItem) = .ok payload →
    payload.size ≤ Evm.LogPrice.eight.weightOf logs
  | [], payload, h => by
    simp only [List.map_nil, joinEncodings, Except.ok.injEq] at h
    subst h
    exact Nat.zero_le _
  | l :: ls, payload, h => by
    obtain ⟨head, tail, hHead, hTail, rfl⟩ := joinEncodings_cons_ok _ _ _ h
    have hl := Evm.encode_log_size_le_logBytes l head hHead
    have hls := joinEncodings_logs_size_le ls tail hTail
    have hw : Evm.LogPrice.eight.weightOf (l :: ls) =
        Evm.logBytes l + Evm.LogPrice.eight.weightOf ls := by
      simp [Evm.LogPrice.weightOf, Evm.LogPrice.eight]
    rw [hw, ByteArray.size_append]
    omega

/-- A wire receipt whose cumulative gas is below `2^64` encodes to at most 62 bytes and its logs.

Its logs take at most their weights of eight. -/
private theorem encode_wireReceipt_size_le {r : WireReceipt fork} {e : ByteArray}
    (hcum : r.cumulativeGasUsed < 2 ^ 64) (h : encode (Codec.toItem r) = .ok e) :
    e.size ≤ 62 + Evm.LogPrice.eight.weightOf r.logs := by
  have h' : encode (.list [Codec.toItem r.txType, Codec.toItem r.outcome,
      Codec.toItem r.cumulativeGasUsed, Codec.toItem r.logs]) = .ok e := h
  obtain ⟨payload, pre, hJoin, hPre, rfl⟩ := encode_list_ok _ e h'
  obtain ⟨et, r1, het, hr1, rfl⟩ := joinEncodings_cons_ok _ _ _ hJoin
  obtain ⟨eo, r2, heo, hr2, rfl⟩ := joinEncodings_cons_ok _ _ _ hr1
  obtain ⟨eg, r3, heg, hr3, rfl⟩ := joinEncodings_cons_ok _ _ _ hr2
  obtain ⟨el, r4, hel, hr4, rfl⟩ := joinEncodings_cons_ok _ _ _ hr3
  have hr4' : r4 = .empty := by
    simp only [joinEncodings, Except.ok.injEq] at hr4
    exact hr4.symm
  subst hr4'
  -- The type, a scalar below 256, takes at most 2 bytes.
  have hts := encode_scalar_size_le (k := 1) (by have := r.txType.toNat_lt; omega) (by omega) het
  -- The outcome: a root of 32 bytes takes 33, and a status of at most 1 byte takes 2.
  have hos : eo.size ≤ 33 := by
    cases ho : r.outcome with
    | postState _ root =>
      rw [ho] at heo
      have hst : (ByteArray.mk root.toArray).size = 32 := by simp [ByteArray.size]
      have := (encode_bytes_size_le ⟨root.toArray⟩ eo heo).2 (by omega)
      omega
    | status _ b =>
      rw [ho] at heo
      have := encode_scalar_size_le (k := 1) (by cases b <;> decide) (by omega) heo
      omega
  -- The cumulative gas, below `2^64`, takes at most 9 bytes.
  have hgs := encode_scalar_size_le (k := 8) (by simpa using hcum) (by omega) heg
  -- The logs take a prefix of at most 9 bytes and their encodings.
  have hl : Codec.toItem r.logs = Item.list (r.logs.map Codec.toItem) := rfl
  rw [hl] at hel
  obtain ⟨pl, ppre, hpl, hppre, rfl⟩ := encode_list_ok _ el hel
  have hpls := joinEncodings_logs_size_le r.logs pl hpl
  have hppre9 := (lengthPrefix_size_le _ _ _ hppre).1
  have hpre9 := (lengthPrefix_size_le _ _ _ hPre).1
  have hempty : (ByteArray.empty).size = 0 := rfl
  simp only [ByteArray.size_append, hempty]
  omega

/-- Logs whose weights of eight add up to less than `2^62` join their encodings. -/
private theorem joinEncodings_logs_ok :
    (logs : List Log) → Evm.LogPrice.eight.weightOf logs < 2 ^ 62 →
    ∃ payload, joinEncodings (logs.map Codec.toItem) = .ok payload
  | [], _ => ⟨.empty, rfl⟩
  | l :: ls, h => by
    have hw : Evm.LogPrice.eight.weightOf (l :: ls) =
        Evm.logBytes l + Evm.LogPrice.eight.weightOf ls := by
      simp [Evm.LogPrice.weightOf, Evm.LogPrice.eight]
    rw [hw] at h
    -- The weight of four is at most the weight of eight, plus 8.
    obtain ⟨e, he, -⟩ := Evm.encode_log_size_le l (by
      unfold Evm.logWeight
      unfold Evm.logBytes at h
      omega)
    obtain ⟨tail, htail⟩ := joinEncodings_logs_ok ls (by omega)
    exact ⟨e ++ tail, by
      rw [List.map_cons, joinEncodings_cons]
      simp only [Codec.encode] at he
      simp [he, htail, bind, Except.bind, pure, Except.pure]⟩

/-- A wire receipt encodes when its cumulative gas is below `2^64` and its logs weigh below `2^62`.

The weight is the total weight of eight of its logs. -/
private theorem encode_wireReceipt_exists {r : WireReceipt fork}
    (hcum : r.cumulativeGasUsed < 2 ^ 64) (hlogs : Evm.LogPrice.eight.weightOf r.logs < 2 ^ 62) :
    ∃ e, encode (Codec.toItem r) = .ok e := by
  have scalarOk : ∀ n, n < 2 ^ 64 → ∃ e, encode (Item.scalar n) = .ok e ∧ e.size ≤ 9 := by
    intro n hn
    have hb := bigEndian_size_le n 8 (by simpa using hn)
    obtain ⟨e, he⟩ := (encode_bytes_succeeds_iff (bigEndian n)).mpr (by omega)
    exact ⟨e, he, encode_scalar_size_le (k := 8) (by simpa using hn) (by omega) he⟩
  obtain ⟨et, het, hets⟩ := scalarOk r.txType.toNat (by have := r.txType.toNat_lt; omega)
  replace het : encode (Codec.toItem r.txType) = .ok et := het
  obtain ⟨eo, heo, heos⟩ : ∃ e, encode (Codec.toItem r.outcome) = .ok e ∧ e.size ≤ 33 := by
    cases r.outcome with
    | postState _ root =>
      have hst : (ByteArray.mk root.toArray).size = 32 := by simp [ByteArray.size]
      obtain ⟨e, he⟩ := (encode_bytes_succeeds_iff ⟨root.toArray⟩).mpr (by omega)
      exact ⟨e, he, by have := (encode_bytes_size_le _ e he).2 (by omega); omega⟩
    | status _ b =>
      obtain ⟨e, he, hs⟩ := scalarOk b.toNat (by cases b <;> decide)
      exact ⟨e, he, by omega⟩
  obtain ⟨eg, heg, hegs⟩ := scalarOk r.cumulativeGasUsed hcum
  replace heg : encode (Codec.toItem r.cumulativeGasUsed) = .ok eg := heg
  obtain ⟨pl, hpl⟩ := joinEncodings_logs_ok r.logs hlogs
  have hpls := joinEncodings_logs_size_le r.logs pl hpl
  obtain ⟨el, hel⟩ := (encode_list_succeeds_iff _ pl hpl).mpr (by omega)
  have hels := encode_list_size_le _ pl el hpl hel
  have hJoin : joinEncodings [Codec.toItem r.txType, Codec.toItem r.outcome,
      Codec.toItem r.cumulativeGasUsed, Codec.toItem r.logs] =
      .ok (et ++ (eo ++ (eg ++ (el ++ .empty)))) := by
    have hl : Codec.toItem r.logs = Item.list (r.logs.map Codec.toItem) := rfl
    rw [hl]
    simp only [joinEncodings_cons, het, heo, heg, hel, bind, Except.bind, pure, Except.pure]
    rfl
  have hempty : (ByteArray.empty).size = 0 := rfl
  exact (encode_list_succeeds_iff _ _ hJoin).mpr (by
    simp only [ByteArray.size_append, hempty]
    omega)

/-- Each receipt of a body that runs has the logs of its transaction, which its gas pays for. -/
private theorem applyTransactions_receipt_logs {env : Evm.BlockEnvironment fork}
    -- Take the body state, the transactions and the output of the run.
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    -- The transactions run on the body with the output `output`.
    (h : applyTransactions env body transactions = .ok output)
    -- Take an index `i`.
    (i : Nat)
    -- There is a receipt at index `i`.
    (hi : i < output.receipts.length) :
    -- There is a transaction at index `i`.
    ∃ ht : i < transactions.length,
      -- Its gas limit is at least 12000.
      Evm.GasCosts.TX_BASE_COST ≤ transactions[i].gas.toNat ∧
        -- Eight times its log weight is at most the limit less 12000, plus 1464 for a transfer log.
        8 * Evm.LogPrice.eight.weightOf output.receipts[i].2.logs ≤
          transactions[i].gas.toNat - Evm.GasCosts.TX_BASE_COST + 1464 := by
  have hlen := applyTransactions_receipts_length h
  have ht : i < transactions.length := by omega
  refine ⟨ht, ?_⟩
  obtain ⟨-, hSteps⟩ := applyTransactions_steps (fun a b => a.receipts <+: b.receipts)
    (fun _ => List.prefix_refl _) (fun hab hbc => hab.trans hbc)
    (fun hStep => by
      obtain ⟨_, _, hr⟩ := applyTransaction_receipts hStep
      rw [hr]
      exact List.prefix_append _ _) h
  obtain ⟨before, next, hBefore, hNext, hPrefix⟩ := hSteps i ht
  have hbl : before.receipts.length = i := by
    rw [applyTransactions_receipts_length hBefore, List.length_take]
    omega
  obtain ⟨run, rfl⟩ := applyTransaction_steps hNext
  -- The receipt at `i` is the one that the run of the transaction at `i` adds.
  have hat : output.receipts[i] = run.result.receipts[i]'(by
      simp [hbl]) :=
    (List.IsPrefix.getElem hPrefix _).symm
  have hlogs : (run.result.receipts[i]'(by simp [hbl])).2.logs =
      run.out.logs.toList := by
    simp [List.getElem_append_right, hbl, makeReceipt]
  rw [hat, hlogs]
  -- The transaction passed its checks, so its intrinsic gas is at least the base cost.
  have hvalid := Transactions.checkInclusion_validateTransaction run.includedOk
  obtain ⟨hgasEq, -⟩ := Transactions.validateTransaction_ok hvalid
  have hbase := Transactions.TX_BASE_COST_le_intrinsicGas fork run.included.sender
    transactions[i]
  have hge := Transactions.validateTransaction_gas_ge hvalid
  have hlogsBound := Transactions.processTransaction_weightOf Evm.LogPrice.eight run.outOk
  have hallow' : Evm.LogPrice.eight.allowance fork ≤ 1464 := by
    unfold Evm.LogPrice.allowance
    split <;> simp [Evm.LogPrice.eight]
  refine ⟨hge, ?_⟩
  change Evm.LogPrice.eight.factor * _ ≤ _
  omega

/-- The receipts of a block that passes its transition record their gas in 64 bits.

Its transactions have gas limits below `2^64` too.

Before Fusaka, that needs the gas limit of the block below `2^64`. -/
private theorem cumulativeGasUsed_lt_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    (checked : stateTransitionWith .none chain block checkSeal = .ok result)
    (hGas : fork < .fusaka → block.header.gasLimit < 2 ^ 64) :
    (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
      ∀ p ∈ result.output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  obtain ⟨-, -, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, txs, -, -, hTxs, hReceipts⟩ := applyBody_receipts hApply
  by_cases early : fork < .fusaka
  · -- Before Fusaka, each gas limit and each cumulative gas is at most the gas limit of the block.
    have hlt : fork < .glamsterdam := Nat.lt_of_lt_of_le early (by decide)
    refine ⟨fun tx htx => Nat.lt_of_le_of_lt (applyTransactions_txGas_le hTxs tx htx)
      (hGas early), fun p hp => ?_⟩
    rw [hReceipts] at hp
    exact Nat.lt_of_le_of_lt (applyTransactions_cumulativeGasUsed_le_of_lt hlt hTxs p hp)
      (hGas early)
  · -- From Fusaka, the caps on the transactions bound both, for a block of any gas limit.
    have hpost : stateTransition chain block checkSeal = .ok result.post := by
      rw [stateTransition, checked]
      rfl
    obtain ⟨hgas, hashes', output, hHashes', hApply', hcum⟩ :=
      stateTransition_gas_lt_of_fusaka (Nat.not_lt.mp early) hpost
    rw [hHashes] at hHashes'
    cases hHashes'
    rw [hApply] at hApply'
    cases hApply'
    exact ⟨hgas, hcum⟩

/-- Each receipt of a block that passes its transition has a wire form within EIP-7975's bound. -/
theorem WireReceipt.encode_size_le_of_stateTransitionWith {chain : BlockChain}
    -- Take the block and its result.
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal = .ok result)
    -- Before Fusaka, assume the gas limit of the block below `2^64`.
    (hGas : fork < .fusaka → block.header.gasLimit < 2 ^ 64)
    -- Take an index `i`.
    (i : Nat)
    -- There is a receipt at index `i`.
    (hi : i < result.output.receipts.length) :
    -- There is a transaction at index `i`, and the wire form of the receipt encodes to `e`.
    ∃ ht : i < block.transactions.length, ∃ e,
      encode (Codec.toItem (WireReceipt.ofConsensus result.output.receipts[i])) = .ok e ∧
        -- In bytes, `e` is at most the gas limit of the transaction divided by 8, rounded down.
        e.size ≤ block.transactions[i].gas.toNat / 8 := by
  obtain ⟨-, -, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, txs, -, -, executed, receiptsEq⟩ := applyBody_receipts applied
  obtain ⟨hgas, hcum⟩ := cumulativeGasUsed_lt_of_stateTransitionWith checked hGas
  have hi' : i < txs.receipts.length := by rw [← receiptsEq]; exact hi
  obtain ⟨ht, hge, hlogs⟩ := applyTransactions_receipt_logs executed i hi'
  have hr : result.output.receipts[i] = txs.receipts[i] := by simp [receiptsEq]
  have hcumi := hcum _ (by rw [receiptsEq]; exact List.getElem_mem hi')
  have hgasi := hgas _ (List.getElem_mem ht)
  simp only [GasCosts.TX_BASE_COST] at hge hlogs
  refine ⟨ht, ?_⟩
  rw [hr]
  generalize txs.receipts[i] = q at hcumi hlogs ⊢
  obtain ⟨t, rc⟩ := q
  dsimp only at hlogs hcumi
  -- The logs weigh below `2^62`, since the gas limit is below `2^64`.
  obtain ⟨e, he⟩ := encode_wireReceipt_exists (r := WireReceipt.ofConsensus (t, rc)) hcumi
    (by simp only [WireReceipt.ofConsensus]; omega)
  refine ⟨e, he, ?_⟩
  have hsize := encode_wireReceipt_size_le (r := WireReceipt.ofConsensus (t, rc)) hcumi he
  simp only [WireReceipt.ofConsensus] at hsize
  rw [Nat.le_div_iff_mul_le (by decide)]
  omega

/-- Two lists related item by item have one length, and relate the items at each index. -/
private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    {xs : List α} → {ys : List β} → List.Forall₂ R xs ys →
      xs.length = ys.length ∧ ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]
  | [], [], .nil => ⟨rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | _ :: _, _ :: _, .cons hr rest => by
    obtain ⟨hlen, hall⟩ := forall₂_getElem rest
    refine ⟨by simp [hlen], fun i hx hy => ?_⟩
    cases i with
    | zero => exact hr
    | succ i => exact hall i (by simpa using hx) (by simpa using hy)

/-- The wire forms of the receipts of a block that passes its transition pass EIP-7975's checks. -/
theorem checkPartialReceipts_of_stateTransitionWith {chain : BlockChain}
    -- Take the block and its result.
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal = .ok result)
    -- Before Fusaka, assume the gas limit of the block below `2^64`.
    (hGas : fork < .fusaka → block.header.gasLimit < 2 ^ 64)
    -- Take the items and their sizes.
    {items : List Item} {sizes : List Nat}
    -- The items are a prefix of the wire forms.
    (first : items <+: (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem)
    -- Each size is that of the encoding of its item.
    (sized : List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) items sizes)
    -- Take a supplied block gas limit.
    {blockGasLimit : Nat}
    -- Assume the sizes add up to at most that limit divided by 8, rounded down.
    (total : sizes.sum ≤ blockGasLimit / 8) :
    -- The sizes pass the checks, with the gas limits of the transactions of the block.
    checkPartialReceipts (block.transactions.map (·.gas.toNat)) blockGasLimit sizes = .ok () := by
  obtain ⟨hlen, hsized⟩ := forall₂_getElem sized
  have hpre := first.length_le
  simp only [List.length_map] at hpre
  refine checkPartialReceipts_eq_ok_iff.mpr ⟨?_, fun i hs hg => ?_, total⟩
  · obtain ⟨-, -, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
    obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
    obtain ⟨_, _, txs, -, -, executed, receiptsEq⟩ := applyBody_receipts applied
    have := applyTransactions_receipts_length executed
    simp only [List.length_map]
    rw [receiptsEq] at hpre
    omega
  · have hi : i < items.length := by omega
    have hr : i < result.output.receipts.length := by omega
    obtain ⟨ht, hbound⟩ :=
      WireReceipt.encode_size_le_of_stateTransitionWith checked hGas i hr
    obtain ⟨e, he, hsize⟩ := hsized i hi (by omega)
    have hitem : items[i] =
        Codec.toItem (WireReceipt.ofConsensus result.output.receipts[i]) := by
      rw [List.IsPrefix.getElem first hi]
      simp
    rw [hitem] at he
    obtain ⟨e', he', hle⟩ := hbound
    rw [he] at he'
    cases he'
    simp only [List.getElem_map]
    omega

/-- Pairs that each relate their two parts relate their lists of first and second parts. -/
private theorem forall₂_map_fst_snd {α β : Type} {R : α → β → Prop} :
    (l : List (α × β)) → (∀ p ∈ l, R p.1 p.2) → List.Forall₂ R (l.map Prod.fst) (l.map Prod.snd)
  | [], _ => .nil
  | p :: ps, h => .cons (h p (by simp)) (forall₂_map_fst_snd ps fun q hq => h q (by simp [hq]))

/-- From eth/70, when a run of receipt parts completes for a block that passes its transition. -/
theorem receiveHeldParts_receiveReceiptsPart_iff_total_of_stateTransitionWith
    -- Take the chain, the block, its result and the version.
    {chain : BlockChain} {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork} {version : EthVersion}
    -- The version is eth/70 or later.
    (hv : .eth70 ≤ version)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal = .ok result)
    -- Before Fusaka, assume the gas limit of the block below `2^64`.
    (hGas : fork < .fusaka → block.header.gasLimit < 2 ^ 64)
    -- Take a supplied block gas limit, the held receipts, the parts, the last part and the list.
    {blockGasLimit : Nat} {held finalPart retained : List (Item × Nat)}
    {parts : List (List (Item × Nat))} {items : List Item}
    -- The items of the held receipts, the parts and the last part are the wire forms, in order.
    (assembled : ((held ++ parts.flatten) ++ finalPart).map Prod.fst =
      (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem)
    -- Each held receipt and each receipt of a part comes with the size of its encoding.
    (sized : ∀ p ∈ held ++ parts.flatten, ∃ e, encode p.1 = .ok e ∧ e.size = p.2) :
    -- With the gas limits of the transactions, the node keeps each part cut short.
    (receiveHeldParts version fork block.header.receiptRoot
        (block.transactions.map (·.gas.toNat)) blockGasLimit held parts = some retained ∧
      -- It then reads the last part with the flag clear, and the list completes with `items`.
      receiveReceiptsPart version fork block.header.receiptRoot
        (block.transactions.map (·.gas.toNat)) blockGasLimit retained retained.length finalPart
        false = .complete items) ↔
      -- The list held before the last part is the held receipts followed by every part.
      retained = held ++ parts.flatten ∧
        -- The completed list is the wire forms, which match the root by the transition.
        items = (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem ∧
        -- With no part before the last, the held receipts are not checked.
        (parts = [] ∨
          -- Otherwise the list held has fewer receipts than the block has transactions.
          retained.length < block.transactions.length ∧
          -- Instead of the checks of EIP-7975, its sizes add up to at most the limit divided by 8.
          (retained.map Prod.snd).sum ≤ blockGasLimit / 8) := by
  rw [receiveHeldParts_receiveReceiptsPart_iff_of_stateTransitionWith hv checked assembled]
  constructor
  · rintro ⟨rfl, rfl, last⟩
    refine ⟨rfl, rfl, last.imp id fun ⟨hl, hc⟩ => ⟨by simpa using hl, ?_⟩⟩
    exact (checkPartialReceipts_eq_ok_iff.mp hc).2.2
  · rintro ⟨rfl, rfl, last⟩
    refine ⟨rfl, rfl, last.imp id fun ⟨hl, ht⟩ => ⟨by simpa using hl, ?_⟩⟩
    -- The held receipts are the first wire forms, each with the size of its encoding.
    have first : (held ++ parts.flatten).map Prod.fst <+:
        (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem := by
      rw [← assembled, List.map_append (l₁ := held ++ parts.flatten)]
      exact List.prefix_append _ _
    exact checkPartialReceipts_of_stateTransitionWith checked hGas first
      (forall₂_map_fst_snd _ sized) ht

end EthLib.Execution.Network
