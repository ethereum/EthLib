module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Network.Message
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Transactions.LogsPaid

/-!
# Proofs: completed eth receipts and block execution

A block that passes its transition gives receipts with wire forms that complete against its root.

Each wire form meets its size bound of EIP-7975, with a cap on the block gas before Fusaka.

A completed list has their bytes, and is those items, or names a collision.

From Fusaka, each wire form takes at most 2 MiB.

From eth/70, parts that carry those wire forms complete them exactly when the last list held passes.

With parts before the last, it needs fewer receipts than gas limits and the EIP-7975 checks.

From Glamsterdam, bounded answers of a node that keeps the wire forms deliver such parts.

[EIP-7642][eth69] and [EIP-7975][eth70] give the wire forms and partial lists.

[eth69]: https://eips.ethereum.org/EIPS/eip-7642#receipts-message-changes
[eth70]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7975.md#specification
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
theorem mapM_toConsensus_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork}
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result) :
    (result.output.receipts.map WireReceipt.ofConsensus).mapM WireReceipt.toConsensus =
      .ok result.output.receipts := by
  obtain ⟨-, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, _, _, _, executed, receiptsEq⟩ := applyBody_receipts applied
  rw [receiptsEq]
  exact WireReceipt.mapM_toConsensus_map_ofConsensus (applyTransactions_receipts executed).1

/-- From eth/69, the wire forms of the receipts of a checked block read back as those receipts. -/
private theorem mapM_consensusOfItem_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool}
    {result : BodyResult fork} {version : EthVersion} (versionOk : version ≠ .eth68)
    (checked : stateTransitionWith .none chain block checkSeal =
      .ok result) :
    ((result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem).mapM
      (consensusOfItem version fork) = .ok result.output.receipts := by
  rw [List.mapM_map]
  have read :
      consensusOfItem version fork ∘ Codec.toItem = WireReceipt.toConsensus (fork := fork) :=
    funext (consensusOfItem_toItem versionOk)
  rw [read]
  exact mapM_toConsensus_of_stateTransitionWith checked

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
      (receiptsRoot_of_runBody (stateTransitionWith_eq_ok.mp checked).2.2.1
        (stateTransitionWith_eq_ok.mp checked).2.2.2)⟩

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
    {firstIndex : Nat} {items : List Item} {decoded : List (TxType × Receipt fork)}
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
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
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
    {firstIndex : Nat} {items : List Item} {decoded : List (TxType × Receipt fork)}
    -- The node reads the last part with the flag clear, and the list completes with `items`.
    (completed : receiveReceiptsPart version fork block.header.receiptRoot gasLimits
      blockGasLimit held firstIndex part false = .complete items)
    -- The list reads as the receipts `decoded`.
    (read : items.mapM (consensusOfItem version fork) = .ok decoded) :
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
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  have wireRead := mapM_consensusOfItem_of_stateTransitionWith versionOk checked
  have peerRoot := (receiptsMatch_eq_true_iff_of_mapM read).mp
    (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
  rcases receiptsRoot_binding peerRoot (receiptsRoot_of_runBody bodyOk checksOk)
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

/-- From Glamsterdam, the execution gas of one transaction pays for its wire receipt. -/
private theorem applyTransaction_receipt_paid {env : BlockEnvironment fork} {index : Nat}
    {before : BodyOutput fork} {tx : Transaction} (hGlam : .glamsterdam ≤ fork)
    (run : ApplyTransactionRun env index before tx {}) :
    8 * (62 + LogPrice.eight.weightOf run.out.logs.toList) ≤ run.out.blockGas.execution := by
  -- The transaction passed its checks, so its gas limit covers an intrinsic gas of at least 12000.
  obtain ⟨hIntrinsic, hMin, -⟩ :=
    validateTransaction_ok (checkInclusion_validateTransaction run.includedOk)
  have hBase := TX_BASE_COST_le_intrinsicGas fork run.included.sender tx
  have hLeast := intrinsicGas_le_minimumGas fork run.included.sender tx
  have hPaid := processTransaction_weightOf_le_blockGas_of_glamsterdam Evm.LogPrice.eight hGlam
    (by omega) run.outOk
  -- The intrinsic gas covers the receipt overhead and one transfer log: `8 * 62 + 1464 ≤ 12000`.
  have hAllowance : Evm.LogPrice.eight.allowance fork = 1464 := by
    simp [Evm.LogPrice.allowance, Evm.LogPrice.eight, hGlam]
  change 8 * _ + _ ≤ _ at hPaid
  simp only [GasCosts.TX_BASE_COST] at hBase
  omega

/-- From Glamsterdam, the execution gas of a body that runs pays for its receipts.

Each receipt counts 62 bytes and its logs at their weights of eight, and each byte costs 8 gas. -/
private theorem applyTransactions_receipts_paid {env : Evm.BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hGlam : .glamsterdam ≤ fork) (h : applyTransactions env body transactions = .ok output) :
    8 * (output.receipts.map fun p => 62 + Evm.LogPrice.eight.weightOf p.2.logs).sum ≤
      output.gas.execution := by
  refine foldlM_ok_invariant (fun before : BodyOutput fork =>
    8 * (before.receipts.map fun p => 62 + Evm.LogPrice.eight.weightOf p.2.logs).sum ≤
      before.gas.execution) ?_ (Nat.zero_le _) h
  rintro before ⟨tx, index⟩ after hBefore hStep
  obtain ⟨run, rfl⟩ := applyTransaction_steps hStep
  have paid := applyTransaction_receipt_paid hGlam run
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, makeReceipt]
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
  obtain ⟨-, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp bodyOk
  have hpost : stateTransition chain block checkSeal = .ok result.postState := by
    rw [stateTransition, checked]
    rfl
  obtain ⟨hgas, hashes', output, hHashes', hApply', hcum⟩ :=
    stateTransition_gas_lt_of_gasLimit hGas hpost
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
  obtain ⟨-, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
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

/-- From Fusaka, the gas that one transaction may spend on execution pays for its wire receipt.

Before Glamsterdam the gas limit is at most `2^24`, and from Glamsterdam the execution gas is. -/
private theorem applyTransaction_receipt_le_two_mib {env : BlockEnvironment fork} {index : Nat}
    {before : BodyOutput fork} {tx : Transaction} (hFusaka : .fusaka ≤ fork)
    (run : ApplyTransactionRun env index before tx {}) :
    62 + LogPrice.eight.weightOf run.out.logs.toList ≤ 2 ^ 21 := by
  have valid := checkInclusion_validateTransaction run.includedOk
  by_cases hGlam : .glamsterdam ≤ fork
  · -- The block counts at most `2^24` execution gas for the transaction.
    have paid := applyTransaction_receipt_paid hGlam run
    have used := processTransaction_blockGas_execution_le_of_glamsterdam hGlam valid run.outOk
    have cap := Nat.le_trans used (executionCapacity_le hGlam tx)
    simp only [GasCosts.TX_MAX_GAS_LIMIT] at cap
    omega
  · -- The gas limit is at most `2^24`, and its intrinsic part of at least 12000 buys no log.
    obtain ⟨hIntrinsic, -, -, -, hCap, -⟩ := validateTransaction_ok valid
    have cap := hCap hFusaka (Nat.lt_of_not_le hGlam)
    have hBase := TX_BASE_COST_le_intrinsicGas fork run.included.sender tx
    have hLogs := processTransaction_weightOf Evm.LogPrice.eight run.outOk
    have hAllowance : Evm.LogPrice.eight.allowance fork ≤ 1464 := by
      unfold Evm.LogPrice.allowance
      split <;> simp [Evm.LogPrice.eight]
    change 8 * _ ≤ _ at hLogs
    simp only [GasCosts.TX_MAX_GAS_LIMIT] at cap
    simp only [GasCosts.TX_BASE_COST] at hBase
    omega

/-- From Fusaka, each wire receipt of a block that passes its transition takes at most 2 MiB.

[EIP-7975's rationale][size] derives that bound from the `2^24` cap of [EIP-7825][eip7825].

From Glamsterdam, [EIP-8037][cap] keeps that cap on the execution gas alone.

[size]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7975.md#rationale
[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#gas-cap
[cap]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model -/
theorem WireReceipt.encode_size_le_two_mib_of_stateTransitionWith {chain : BlockChain}
    -- Take the block and its result.
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    -- The fork is Fusaka or later.
    (hFusaka : .fusaka ≤ fork)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal = .ok result)
    -- Take one of the wire forms of its receipts.
    {x : Item} (hx : x ∈ (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem) :
    -- It encodes to at most `2^21` bytes.
    ∃ e, encode x = .ok e ∧ e.size ≤ 2 ^ 21 := by
  obtain ⟨-, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, txs, -, -, executed, receiptsEq⟩ := applyBody_receipts applied
  -- Each step pays for its own receipt out of at most `2^24` gas.
  have bound : ∀ p ∈ txs.receipts, 62 + LogPrice.eight.weightOf p.2.logs ≤ 2 ^ 21 := by
    refine foldlM_ok_invariant (fun before : BodyOutput fork =>
      ∀ p ∈ before.receipts, 62 + LogPrice.eight.weightOf p.2.logs ≤ 2 ^ 21) ?_ (by simp) executed
    rintro before ⟨tx, index⟩ after prev step
    obtain ⟨run, rfl⟩ := applyTransaction_steps step
    intro p hp
    rcases List.mem_append.mp hp with old | new
    · exact prev p old
    obtain rfl := List.mem_singleton.mp new
    simpa only [makeReceipt] using applyTransaction_receipt_le_two_mib hFusaka run
  -- The cap also keeps every log payload in the domain of the RLP encoder.
  rw [List.map_map] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have cum := (cumulativeGasUsed_lt_of_stateTransitionWith checked
    fun early => absurd hFusaka (Nat.not_le.mpr early)).2 p hp
  have size := bound p (receiptsEq ▸ hp)
  obtain ⟨e, he⟩ := encode_wireReceipt_exists (r := ofConsensus p) cum
    (by simp only [ofConsensus]; omega)
  exact ⟨e, he, Nat.le_trans (encode_wireReceipt_size_le (r := ofConsensus p) cum he) size⟩

/-- The sizes of the encodings of a prefix add up to at most the bounds on the whole list. -/
private theorem sum_sizes_le {α : Type} {form : α → Item} {bound : α → Nat} :
    (xs : List α) → (∀ x ∈ xs, ∀ e, encode (form x) = .ok e → e.size ≤ bound x) →
    {items : List Item} → {sizes : List Nat} → items <+: xs.map form →
    List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) items sizes →
      sizes.sum ≤ (xs.map bound).sum
  | _, _, _, _, _, .nil => Nat.zero_le _
  | [], _, _, _, first, .cons _ _ => absurd (List.eq_nil_of_prefix_nil first) (by simp)
  | x :: xs, within, _, _, first, .cons ⟨e, he, hsize⟩ rest => by
    obtain ⟨rfl, front⟩ := List.cons_prefix_cons.mp first
    have := within x (by simp) e he
    have := sum_sizes_le xs (fun y hy => within y (by simp [hy])) front rest
    simp only [List.map_cons, List.sum_cons]
    omega

/-- From Glamsterdam, the gas used of a block bounds the total size of its encoded wire receipts.

The block must pass its transition.

The bound is that gas divided by 8, in bytes, and it holds for every prefix of the receipts. -/
theorem WireReceipt.sum_encode_size_le_of_stateTransitionWith {chain : BlockChain}
    -- Take the block and its result.
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal = .ok result)
    -- Take the items and their sizes.
    {items : List Item} {sizes : List Nat}
    -- The items are a prefix of the wire forms.
    (first : items <+: (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem)
    -- Each size is that of the encoding of its item.
    (sized : List.Forall₂ (fun item n => ∃ e, encode item = .ok e ∧ e.size = n) items sizes) :
    -- The sizes add up to at most the gas used of the header divided by 8, rounded down.
    sizes.sum ≤ block.header.gasUsed / 8 := by
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, txs, -, -, executed, hOutput⟩ := applyBody_toBodyOutput applied
  have hReceipts : result.output.receipts = txs.receipts := congrArg (·.receipts) hOutput
  have hExecution : result.output.gas.execution = txs.gas.execution :=
    congrArg (·.gas.execution) hOutput
  have hPaid := applyTransactions_receipts_paid hGlam executed
  rw [← hReceipts, ← hExecution] at hPaid
  -- The header records the larger of the execution gas and the state gas.
  have hUsed : result.output.gas.execution ≤ block.header.gasUsed := by
    rw [← (of_outputChecks checksOk).1]
    exact Nat.le_max_left _ _
  -- Each cumulative gas fits in 64 bits, so 62 bytes and the weights of eight bound each size.
  have hCumulative := (cumulativeGasUsed_lt_of_stateTransitionWith checked
    fun early => absurd (Nat.le_trans (by decide) hGlam) (Nat.not_le.mpr early)).2
  rw [List.map_map] at first
  have hSum := sum_sizes_le _
    (fun p hp e he => encode_wireReceipt_size_le (r := WireReceipt.ofConsensus p)
      (hCumulative p hp) he) first sized
  rw [Nat.le_div_iff_mul_le (by decide)]
  refine Nat.le_trans ?_ hUsed
  refine Nat.le_trans ?_ hPaid
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left 8 hSum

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

/-- A block that passes its transition has one receipt per transaction. -/
private theorem receipts_length_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    (checked : stateTransitionWith .none chain block checkSeal = .ok result) :
    result.output.receipts.length = block.transactions.length := by
  obtain ⟨-, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, _, _, _, executed, receiptsEq⟩ := applyBody_receipts applied
  rw [receiptsEq, applyTransactions_receipts_length executed]

/-- The wire forms of the receipts of a block that passes its transition pass EIP-7975's checks.

Before Glamsterdam, the bound on their total is a premise.

Before Fusaka, so is the cap on the gas limit of the block. -/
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
    -- Before Glamsterdam, assume they add up to at most the block gas limit over 8, rounded down.
    (total : fork < .glamsterdam → sizes.sum ≤ block.header.gasLimit / 8) :
    -- The sizes pass the checks, with the gas limits of the transactions and of the block.
    checkPartialReceipts (block.transactions.map (·.gas.toNat)) block.header.gasLimit sizes =
      .ok () := by
  obtain ⟨hlen, hsized⟩ := forall₂_getElem sized
  have hpre := first.length_le
  simp only [List.length_map] at hpre
  -- From Glamsterdam the gas used bounds the total, and the header keeps it within the gas limit.
  have hTotal : sizes.sum ≤ block.header.gasLimit / 8 := by
    by_cases hGlam : .glamsterdam ≤ fork
    · have hPost : stateTransition chain block checkSeal = .ok result.postState := by
        rw [stateTransition, checked]
        rfl
      exact Nat.le_trans
        (WireReceipt.sum_encode_size_le_of_stateTransitionWith hGlam checked first sized)
        (Nat.div_le_div_right (stateTransition_gasUsed_le hPost))
    · exact total (Nat.lt_of_not_le hGlam)
  refine checkPartialReceipts_eq_ok_iff.mpr ⟨?_, fun i hs hg => ?_, hTotal⟩
  · have := receipts_length_of_stateTransitionWith checked
    simp only [List.length_map]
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

/-- From eth/70, when a run of receipt parts completes for a block that passes its transition.

Before Glamsterdam, the list held also meets the bound on the total. -/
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
    -- Take the held receipts, the parts, the last part and the lists that the node ends with.
    {held finalPart retained : List (Item × Nat)} {parts : List (List (Item × Nat))}
    {items : List Item}
    -- The items of the held receipts, the parts and the last part are the wire forms, in order.
    (assembled : ((held ++ parts.flatten) ++ finalPart).map Prod.fst =
      (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem)
    -- Each held receipt and each receipt of a part comes with the size of its encoding.
    (sized : ∀ p ∈ held ++ parts.flatten, ∃ e, encode p.1 = .ok e ∧ e.size = p.2) :
    -- With the gas limits of the transactions and of the block, the node keeps each part cut short.
    (receiveHeldParts version fork block.header.receiptRoot
        (block.transactions.map (·.gas.toNat)) block.header.gasLimit held parts = some retained ∧
      -- It then reads the last part with the flag clear, and the list completes with `items`.
      receiveReceiptsPart version fork block.header.receiptRoot
        (block.transactions.map (·.gas.toNat)) block.header.gasLimit retained retained.length
        finalPart false = .complete items) ↔
      -- The list held before the last part is the held receipts followed by every part.
      retained = held ++ parts.flatten ∧
        -- The completed list is the wire forms, which match the root by the transition.
        items = (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem ∧
        -- With no part before the last, the held receipts are not checked.
        (parts = [] ∨
          -- Otherwise the list held has fewer receipts than the block has transactions.
          retained.length < block.transactions.length ∧
          -- Before Glamsterdam, its sizes also add up to at most the block gas limit divided by 8.
          (fork < .glamsterdam → (retained.map Prod.snd).sum ≤ block.header.gasLimit / 8)) := by
  rw [receiveHeldParts_receiveReceiptsPart_iff_of_stateTransitionWith hv checked assembled]
  constructor
  · rintro ⟨rfl, rfl, last⟩
    refine ⟨rfl, rfl, last.imp id fun ⟨hl, hc⟩ => ⟨by simpa using hl, fun _ => ?_⟩⟩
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

open EthLib.Serialization in
/-- From Glamsterdam, bounded eth/70 replies recover the receipts of a checked block.

Before Glamsterdam, the receiver also checks a bound on the total size, which stays a premise. -/
theorem Message.boundedReceipts_reconstruct_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {result : BodyResult fork}
    {version : EthVersion} {stored : Hash32 → Option (List Item)} {hash : Hash32}
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- The peer uses eth/70 or later.
    (hv : .eth70 ≤ version)
    -- The block passes its transition.
    (checked : stateTransitionWith .none chain block checkSeal = .ok result)
    -- The same lookup supplies the wire forms in order for all requests.
    (available : stored hash =
      some ((result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem))
    -- The caller chooses a request ID at each starting index.
    (idAt : Nat → UInt64) :
    -- The wire forms of the receipts are the complete list.
    let full := (result.output.receipts.map WireReceipt.ofConsensus).map Codec.toItem
    -- Finitely many flagged parts and a final list recover it in order.
    ∃ (parts : List (List Item)) (last : List Item) (size : Item → Nat),
      parts.flatten ++ last = full ∧
      -- Each flagged reply sends a nonempty part at the index after the earlier parts.
      (∀ left part right, parts = left ++ part :: right →
        let n := left.flatten.length
        part ≠ [] ∧
          boundedReceipts stored (idAt n) n [hash] = receipts (idAt n) (some true) [part]) ∧
      -- The last reply has the flag clear.
      (let n := parts.flatten.length
       boundedReceipts stored (idAt n) n [hash] = receipts (idAt n) (some false) [last]) ∧
      -- The receiver uses the size of each encoded item.
      (∀ x ∈ full, ∃ e, Rlp.encode x = .ok e ∧ e.size = size x) ∧
      -- Pair each item with its size and use the gas limits of the checked block.
      let tag := fun x => (x, size x)
      let held := parts.flatten.map tag
      let limits := block.transactions.map (·.gas.toNat)
      -- The receiver keeps all the flagged parts, starting empty.
      receiveHeldParts version fork block.header.receiptRoot limits block.header.gasLimit []
        (parts.map (List.map tag)) = some held ∧
      -- The final part completes the list against the receipts root.
      receiveReceiptsPart version fork block.header.receiptRoot limits block.header.gasLimit
        held held.length (last.map tag) false = .complete full := by
  intro full
  change stored hash = some full at available
  have small : ∀ x ∈ full, ∃ e, Rlp.encode x = .ok e ∧ e.size ≤ 2 ^ 21 :=
    fun _ hx => WireReceipt.encode_size_le_two_mib_of_stateTransitionWith
      (Nat.le_trans (by decide) hGlam) checked hx
  obtain ⟨parts, last, join, steps, done⟩ :=
    boundedReceipts_reconstruct (firstIndex := 0) available idAt (by
      intro n x _ hx
      obtain ⟨e, he, hs⟩ := small x (List.mem_of_getElem? hx)
      exact overflows_receipts_singleton_eq_false _ he hs)
  simp only [List.drop_zero, Nat.zero_add] at join steps done
  -- Choose the actual encoding for each receipt, including those of the final part.
  let size := fun x : Item => (Classical.epsilon fun e => Rlp.encode x = .ok e).size
  have sized : ∀ x ∈ full, ∃ e, Rlp.encode x = .ok e ∧ e.size = size x := by
    intro x hx
    obtain ⟨e, he, -⟩ := small x hx
    exact ⟨_, Classical.epsilon_spec (show ∃ b, Rlp.encode x = .ok b from ⟨e, he⟩), rfl⟩
  refine ⟨parts, last, size, join, steps, done, sized, ?_⟩
  intro tag held limits
  -- Adding sizes preserves the order of receipts across all the parts.
  have assembled : (([] ++ (parts.map (List.map tag)).flatten) ++ last.map tag).map Prod.fst =
      full := by
    rw [List.nil_append, ← List.map_flatten, ← List.map_append, List.map_map, join]
    exact List.map_id _
  have exactSizes : ∀ p ∈ [] ++ (parts.map (List.map tag)).flatten,
      ∃ e, Rlp.encode p.1 = .ok e ∧ e.size = p.2 := by
    rw [List.nil_append, ← List.map_flatten]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact sized x (join ▸ List.mem_append_left last hx)
  -- The transition supplies both size checks and the root check.
  apply (receiveHeldParts_receiveReceiptsPart_iff_total_of_stateTransitionWith hv checked
    (fun early => absurd (Nat.le_trans (by decide) hGlam) (Nat.not_le.mpr early))
    assembled exactSizes).mpr
  refine ⟨by rw [List.nil_append, ← List.map_flatten], rfl, ?_⟩
  by_cases empty : parts = []
  · exact .inl (by rw [empty]; rfl)
  -- The last flagged part leaves a nonempty suffix at the index of the final request.
  have split := (List.take_append_getLast parts empty).symm
  have sent := (steps _ _ [] split).2
  obtain ⟨missing, rest, ne, -, resume⟩ := boundedReceipts_resume (before := []) sent
  have left : parts.flatten.length < full.length := by
    apply Nat.lt_of_not_ge
    intro le
    have ended := List.drop_eq_nil_of_le le
    rw [split, List.flatten_append, List.flatten_singleton, List.length_append] at ended
    simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil, List.drop_zero,
      serveReceipts, available] at resume
    rw [ended] at resume
    exact ne (List.cons.inj resume).1.symm
  -- There is one receipt per transaction, so the held list is still strictly shorter.
  simp only [full, List.length_map, receipts_length_of_stateTransitionWith checked] at left
  exact .inr ⟨by simpa only [held, List.length_map] using left,
    fun early => absurd hGlam (Nat.not_le.mpr early)⟩

end EthLib.Execution.Network
