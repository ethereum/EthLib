module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.Rpc.Raw
public import EthLib.Execution.Proofs.Blocks.Receipt
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
import EthLib.Execution.Proofs.Evm.Call.ContractAddress

/-!
# Proofs: the receipt objects

The lookup of one receipt counts the gas and logs of earlier transactions in its block.

In a valid view, a regular transaction after the lowest block has a receipt object.

This holds even in a block with frame transactions.

The receipt objects of a whole block require a regular receipt for every transaction.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions

namespace BlockRecord

/-- The positions of the elements of a list, from 0, are the numbers below its length. -/
private theorem map_zipIdx_snd {α : Type} (l : List α) (f : Nat → Nat) :
    l.zipIdx.map (fun x => f x.2) = (List.range l.length).map f := by
  have := congrArg (List.map f) (List.zipIdx_map_snd 0 (l := l))
  rw [List.map_map, List.range_eq_range'] at *
  exact this

/-- The fields of a receipt object come from its transaction, its receipt and the block. -/
theorem receiptInfo_eq_ok {r : BlockRecord} {config : ChainConfig}
    -- Take the index of the transaction, the gas and the count of logs before it, and its receipt.
    {index before firstLog : Nat} {tx : Transaction} {receipt : Receipt r.fork}
    -- Take the receipt object.
    {info : ReceiptInfo}
    -- The object is built for the transaction at `index` and its receipt.
    (h : r.receiptInfo config index before firstLog tx receipt = .ok info) :
    -- The object has the index of the transaction.
    info.transactionIndex = index ∧
      -- It has the type of the transaction.
      info.type = tx.type ∧
      -- Its cumulative gas is that of the receipt.
      info.cumulativeGasUsed = receipt.cumulativeGasUsed ∧
      -- Its gas is the cumulative gas of the receipt minus the gas `before`.
      info.gasUsed = receipt.cumulativeGasUsed - before ∧
      -- Its Bloom filter is that of the receipt.
      info.logsBloom = receipt.bloom ∧
      -- Its logs are those of the receipt, in order.
      info.logs.map (·.log) = receipt.logs ∧
      -- The logs are numbered from `firstLog` on, one after the other.
      info.logs.map (·.logIndex) = (List.range receipt.logs.length).map (firstLog + ·) ∧
      -- The receipt has an outcome, and the outcome of the object is that one.
      receipt.outcome?.map outcomeOf = some info.outcome ∧
      -- Its effective gas price is that of the transaction at the base fee of the block.
      info.effectiveGasPrice = effectiveGasPrice r.baseFee tx := by
  unfold receiptInfo logInfos at h
  obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
  have hout' : receipt.outcome?.map outcomeOf = some outcome := by
    cases receipt <;> simp_all [Receipt.outcome?, receiptOutcome]
  obtain ⟨ti, hti, h⟩ := bind_ok_iff.mp h
  obtain ⟨sender, hash, -, -, rfl⟩ := transactionInfo_eq_ok.mp hti
  cases hto : tx.to <;> simp only [hto] at h <;>
    obtain ⟨address, -, h⟩ := bind_ok_iff.mp h <;> cases Except.ok.inj h
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, hout', rfl⟩
    · simp [List.map_map, Function.comp_def]
    · simpa [List.map_map, Function.comp_def] using map_zipIdx_snd receipt.logs (firstLog + ·)

/-- The objects of some receipts are one for each, built with the gas and logs of those before. -/
private theorem receiptInfosFrom_eq_ok {r : BlockRecord} {config : ChainConfig} :
    -- Any transactions with their receipts, any objects, and any start index, gas and log count.
    ∀ {l : List (Transaction × Receipt r.fork)} {infos : List ReceiptInfo}
      {index before firstLog : Nat},
      -- The objects are built for the pairs, from those starts.
      r.receiptInfosFrom config index before firstLog l = .ok infos →
      -- There are as many objects as pairs.
      infos.length = l.length ∧
      -- Each position `k` of the objects has a transaction and a receipt.
      ∀ k (hk : k < infos.length), ∃ tx receipt,
        -- They are the pair at position `k`.
        l[k]? = some (tx, receipt) ∧
        -- Object `k` is the object of that pair at the index `index + k`.
        r.receiptInfo config (index + k)
          -- The gas before is the cumulative gas of the last earlier pair, or `before` if none.
          (((l.take k).map (·.2.cumulativeGasUsed)).getLast?.getD before)
          -- The first log is `firstLog` plus the count of logs of the earlier pairs.
          (firstLog + ((l.take k).map (·.2.logs.length)).sum) tx receipt = .ok infos[k] := by
  intro l
  induction l with
  | nil =>
    intro infos index before firstLog h
    simp only [receiptInfosFrom] at h
    cases h
    simp
  | cons x l ih =>
    intro infos index before firstLog h
    obtain ⟨tx, receipt⟩ := x
    simp only [receiptInfosFrom] at h
    obtain ⟨info, hinfo, h⟩ := bind_ok_iff.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok_iff.mp h
    have h : info :: rest = infos := by simpa [pure, Except.pure] using h
    subst h
    obtain ⟨hlen, hk⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro k hk'
    cases k with
    | zero => exact ⟨tx, receipt, rfl, by simpa using hinfo⟩
    | succ k =>
      have hk'' : k < rest.length := by simpa using hk'
      obtain ⟨tx', receipt', hget, hri⟩ := hk k hk''
      refine ⟨tx', receipt', by simpa using hget, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.getLast?_cons, Option.getD_some,
        List.sum_cons, List.getElem_cons_succ]
      rw [show index + (k + 1) = index + 1 + k by omega,
        show firstLog + (receipt.logs.length + (List.map (fun x => x.2.logs.length) (l.take k)).sum)
          = firstLog + receipt.logs.length + (List.map (fun x => x.2.logs.length) (l.take k)).sum
          by omega]
      exact hri

/-- The object of a receipt names the recipient of its transaction.

A creation has the address that the sender makes at its nonce, and a call has none. -/
theorem receiptInfo_contractAddress {r : BlockRecord} {config : ChainConfig}
    {index before firstLog : Nat} {tx : Transaction} {receipt : Receipt r.fork}
    {info : ReceiptInfo} (h : r.receiptInfo config index before firstLog tx receipt = .ok info) :
    info.to = tx.to ∧ (tx.to.isSome → info.contractAddress = none) ∧
      (tx.to = none → Evm.createAddress info.sender tx.nonce.toNat =
        .ok (info.contractAddress.getD default)) ∧
      (tx.to = none → info.contractAddress.isSome) := by
  unfold receiptInfo logInfos at h
  obtain ⟨outcome, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨ti, hti, h⟩ := bind_ok_iff.mp h
  obtain ⟨sender, hash, -, -, rfl⟩ := transactionInfo_eq_ok.mp hti
  rcases hto : tx.to with _ | a
  · rcases hc : (Evm.createAddress sender tx.nonce.toNat) with e | ca
    · simp [hto, hc, bind, Except.bind, Functor.map, Except.map, Except.mapError] at h
    · simp [hto, hc, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
        Except.mapError] at h
      subst h
      simp [hc]
  · simp [hto, bind, Except.bind, pure, Except.pure] at h
    subst h
    simp

/-- The object of a receipt holds the sender of the lookup of its transaction. -/
private theorem receiptInfo_transactionInfo {r : BlockRecord} {config : ChainConfig}
    {index before firstLog : Nat} {tx : Transaction} {receipt : Receipt r.fork}
    {info : ReceiptInfo} (h : r.receiptInfo config index before firstLog tx receipt = .ok info) :
    ∃ ti, r.transactionInfo index tx = .ok ti ∧ info.sender = ti.sender := by
  unfold receiptInfo at h
  obtain ⟨outcome, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨ti, hti, h⟩ := bind_ok_iff.mp h
  cases hto : tx.to <;> simp only [hto] at h <;>
    obtain ⟨address, -, h⟩ := bind_ok_iff.mp h <;> cases Except.ok.inj h
  all_goals exact ⟨ti, hti, rfl⟩

/-- The object of a receipt has blob fields exactly for a blob transaction. -/
theorem receiptInfo_blob {r : BlockRecord} {config : ChainConfig}
    {index before firstLog : Nat} {tx : Transaction} {receipt : Receipt r.fork}
    {info : ReceiptInfo}
    -- The receipt object of the transaction and its receipt is `info`.
    (h : r.receiptInfo config index before firstLog tx receipt = .ok info) :
    -- The blob fields of the object depend on the type of the transaction, as below.
    info.blob = match tx with
      -- A blob transaction has a blob gas of `2^17` for each of its versioned hashes.
      | .blob t => some (2 ^ 17 * t.blobVersionedHashes.length,
          -- From Dencun, its price is the base fee per blob gas at the header's excess blob gas.
          if hd : .dencun ≤ r.fork then
            Fees.BlobBaseFee.getBaseFeePerBlobGas
              -- That base fee follows the blob schedule of the chain at the number and timestamp.
              (Fees.BlobBaseFee.chainBlobSchedule config r.fork r.block.header.number
                r.block.header.timestamp.toNat hd)
              (r.block.header.excessBlobGas hd).toNat
          -- Before Dencun, the definition sets the price to 0.
          else 0)
      -- Any other transaction has no blob fields.
      | _ => none := by
  unfold receiptInfo at h
  obtain ⟨outcome, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨ti, -, h⟩ := bind_ok_iff.mp h
  cases hto : tx.to <;> simp only [hto] at h <;>
    obtain ⟨address, -, h⟩ := bind_ok_iff.mp h <;> cases Except.ok.inj h
  all_goals rcases tx <;> rfl

/-- The receipt objects of a block are one for each receipt, in order.

The object at index `k` is that of the transaction at `k` and its receipt. -/
theorem receiptInfos_eq_ok {r : BlockRecord} {config : ChainConfig} {infos : List ReceiptInfo}
    (h : r.receiptInfos config = .ok infos) :
    infos.length = r.receipts.length ∧ r.block.transactions.length = r.receipts.length ∧
      ∀ k (hk : k < infos.length), ∃ tx receipt, r.block.transactions[k]? = some tx ∧
        r.receipts[k]?.map Prod.snd = some receipt ∧
        r.receiptInfo config k (r.gasBefore k) (r.logsBefore k) tx receipt = .ok infos[k] := by
  unfold receiptInfos at h
  have hl : r.block.transactions.length = r.receipts.length := by
    by_cases hl : r.block.transactions.length = r.receipts.length
    · exact hl
    · simp [hl] at h
  simp only [hl, ↓reduceIte] at h
  obtain ⟨hlen, hk⟩ := receiptInfosFrom_eq_ok h
  have hzip : (r.block.transactions.zip (r.receipts.map (·.2))).length = r.receipts.length := by
    simp [hl]
  refine ⟨hlen.trans hzip, hl, fun k hk' => ?_⟩
  obtain ⟨tx, receipt, hget, hri⟩ := hk k hk'
  have htake : ∀ k, (((r.block.transactions.zip (r.receipts.map (·.2))).take k).map
      Prod.snd : List (Receipt r.fork)) = (r.receipts.take k).map (·.2) := by
    intro k
    have hz : ∀ {α β : Type} (a : List α) (b : List β), (a.zip b).take k =
        (a.take k).zip (b.take k) := fun a b => by simp [List.zip, List.take_zipWith]
    rw [hz, List.map_snd_zip, List.map_take]
    simp [hl]
  refine ⟨tx, receipt, (List.getElem?_zip_eq_some.mp hget).1, ?_, ?_⟩
  · have := (List.getElem?_zip_eq_some.mp hget).2
    simpa using this
  · have e1 : ((r.block.transactions.zip (r.receipts.map (·.2))).take k).map
        (·.2.cumulativeGasUsed) = (r.receipts.take k).map (·.2.cumulativeGasUsed) := by
      have := congrArg (List.map (·.cumulativeGasUsed)) (htake k)
      simpa [List.map_map, Function.comp_def] using this
    have e2 : ((r.block.transactions.zip (r.receipts.map (·.2))).take k).map
        (·.2.logs.length) = (r.receipts.take k).map (·.2.logs.length) := by
      have := congrArg (List.map (·.logs.length)) (htake k)
      simpa [List.map_map, Function.comp_def] using this
    rw [e1, e2] at hri
    simpa [gasBefore, logsBefore] using hri

/-- Each log object of a receipt object of a block has the hash of that block. -/
theorem receiptInfo_blockHash {r : BlockRecord} {config : ChainConfig}
    {index before firstLog : Nat} {tx : Transaction} {receipt : Receipt r.fork}
    {info : ReceiptInfo} (h : r.receiptInfo config index before firstLog tx receipt = .ok info) :
    ∀ l ∈ info.logs, l.blockHash = r.hash := by
  unfold receiptInfo logInfos at h
  -- The outcome of the receipt comes first, then the hash and the sender of the transaction.
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨ti, hti, h⟩ := bind_ok_iff.mp h
  obtain ⟨sender, hash, -, -, rfl⟩ := transactionInfo_eq_ok.mp hti
  cases hto : tx.to <;> simp only [hto] at h <;>
    obtain ⟨address, -, h⟩ := bind_ok_iff.mp h <;> cases Except.ok.inj h
  all_goals
    simp only [List.mem_map, Prod.exists]
    rintro l ⟨x, i, -, rfl⟩
    rfl

/-- Each log object of the receipt objects of a block has the hash of that block. -/
theorem receiptInfos_blockHash {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    ∀ info ∈ infos, ∀ l ∈ info.logs, l.blockHash = r.hash := by
  intro info hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  obtain ⟨_, _, _, _, hri⟩ := (receiptInfos_eq_ok h).2.2 k hk
  exact receiptInfo_blockHash hri

/-- The object of a receipt is built when its transaction has a hash and a sender.

Computing the address of a creation never fails, since each nonce is below `2^256`. -/
private theorem exists_receiptInfo {r : BlockRecord} (config : ChainConfig)
    (index before firstLog : Nat) {tx : Transaction} (receipt : Receipt r.fork)
    (hr : receipt.isFrame = false)
    (hs : ∃ sender, recoverSender r.fork tx = .ok sender)
    (hh : ∃ hash, transactionHash tx = .ok hash) :
    ∃ info, r.receiptInfo config index before firstLog tx receipt = .ok info := by
  obtain ⟨sender, hs⟩ := hs
  obtain ⟨hash, hh⟩ := hh
  have hti := (transactionInfo_eq_ok (index := index)).mpr ⟨sender, hash, hs, hh, rfl⟩
  obtain ⟨address, ha⟩ := Evm.createAddress_ok sender (BitVec.isLt tx.nonce)
  unfold receiptInfo
  cases receipt with
  | frame => cases hr
  | regular outcome gas bloom logs =>
    cases tx.to with
    | none =>
      simp [receiptOutcome, hti, ha, bind, Except.bind, pure, Except.pure, Functor.map,
        Except.map, Except.mapError]
    | some _ => simp [receiptOutcome, hti, bind, Except.bind, pure, Except.pure]

/-- From any index, receipt objects are built when each transaction has a hash and a sender. -/
private theorem exists_receiptInfosFrom {r : BlockRecord} (config : ChainConfig) :
    ∀ {l : List (Transaction × Receipt r.fork)} (index before firstLog : Nat),
      (∀ p ∈ l, p.2.isFrame = false ∧ (∃ sender, recoverSender r.fork p.1 = .ok sender) ∧
        ∃ hash, transactionHash p.1 = .ok hash) →
      ∃ infos, r.receiptInfosFrom config index before firstLog l = .ok infos := by
  intro l
  induction l with
  | nil => exact fun _ _ _ _ => ⟨[], by simp only [receiptInfosFrom]⟩
  | cons x l ih =>
    intro index before firstLog hl
    obtain ⟨tx, receipt⟩ := x
    obtain ⟨hr, hs, hh⟩ := hl (tx, receipt) List.mem_cons_self
    obtain ⟨info, hinfo⟩ := exists_receiptInfo config index before firstLog receipt hr hs hh
    obtain ⟨infos, hinfos⟩ := ih (index + 1) receipt.cumulativeGasUsed
      (firstLog + receipt.logs.length) fun p hp => hl p (List.mem_cons_of_mem _ hp)
    exact ⟨info :: infos, by
      simp [receiptInfosFrom, hinfo, hinfos, bind, Except.bind, pure, Except.pure]⟩

/-- A receipt object uses the hash of its transaction to identify each of its logs. -/
private theorem receiptInfo_logs {r : BlockRecord} {config : ChainConfig}
    {index before firstLog : Nat} {tx : Transaction} {receipt : Receipt r.fork}
    {info : ReceiptInfo} (h : r.receiptInfo config index before firstLog tx receipt = .ok info) :
    ∃ hash, transactionHash tx = .ok hash ∧
      info.logs = r.logInfos index firstLog hash receipt.logs := by
  unfold receiptInfo at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨ti, hti, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hash, -, hh, rfl⟩ := transactionInfo_eq_ok.mp hti
  cases hto : tx.to <;> simp only [hto] at h <;>
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h <;> cases Except.ok.inj h
  all_goals exact ⟨hash, hh, rfl⟩

/-- Reading logs directly keeps the order and indices of the logs in the receipt objects. -/
private theorem receiptLogsFrom_of_receiptInfosFrom {r : BlockRecord} {config : ChainConfig}
    {index before firstLog : Nat} {pairs : List (Transaction × Receipt r.fork)}
    {infos : List ReceiptInfo} (h : r.receiptInfosFrom config index before firstLog pairs =
      .ok infos) :
    r.receiptLogsFrom index firstLog pairs = .ok (infos.flatMap (·.logs)) := by
  induction pairs generalizing index before firstLog infos with
  | nil => cases h; rfl
  | cons p pairs ih =>
    obtain ⟨tx, receipt⟩ := p
    simp only [receiptInfosFrom] at h
    obtain ⟨info, hi, h⟩ := bind_ok_iff.mp h
    obtain ⟨tail, ht, h⟩ := bind_ok_iff.mp h
    cases Except.ok.inj h
    obtain ⟨hash, hh, heq⟩ := receiptInfo_logs hi
    simp only [receiptLogsFrom, hh, Except.mapError, ih ht, bind, Except.bind,
      List.flatMap_cons, heq, pure, Except.pure]

/-- When a block has receipt objects, their logs are exactly those of the stored receipts. -/
theorem receiptLogs_of_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    r.receiptLogs = .ok (infos.flatMap (·.logs)) := by
  have hl := (receiptInfos_eq_ok h).2.1
  simp only [receiptLogs, receiptInfos, hl, ↓reduceIte] at h ⊢
  exact receiptLogsFrom_of_receiptInfosFrom h

/-- The logs keep the order of the receipts and identify the transactions that wrote them. -/
private theorem receiptLogsFrom_eq_ok {r : BlockRecord} {index firstLog : Nat}
    {pairs : List (Transaction × Receipt r.fork)} {logs : List LogInfo}
    (h : r.receiptLogsFrom index firstLog pairs = .ok logs) :
    logs.map (·.log) = pairs.flatMap (·.2.logs) ∧
      logs.map (·.logIndex) = (List.range logs.length).map (firstLog + ·) ∧
      ∀ l ∈ logs, l.blockHash = r.hash ∧ ∃ k tx receipt, l.transactionIndex = index + k ∧
        pairs[k]? = some (tx, receipt) ∧ transactionHash tx = .ok l.transactionHash ∧
          l.log ∈ receipt.logs := by
  induction pairs generalizing index firstLog logs with
  | nil =>
    cases h
    simp
  | cons p pairs ih =>
    obtain ⟨tx, receipt⟩ := p
    simp only [receiptLogsFrom] at h
    obtain ⟨hash, hh, h⟩ := bind_ok_iff.mp h
    obtain ⟨tail, ht, h⟩ := bind_ok_iff.mp h
    cases Except.ok.inj h
    obtain ⟨hl, hi, hm⟩ := ih ht
    refine ⟨?_, ?_, ?_⟩
    · simp [logInfos, List.map_map, Function.comp_def, hl]
    · have hidx : (r.logInfos index firstLog hash receipt.logs).map (·.logIndex) =
          (List.range receipt.logs.length).map (firstLog + ·) := by
        simpa [logInfos, List.map_map, Function.comp_def] using
          map_zipIdx_snd receipt.logs (firstLog + ·)
      rw [List.map_append, hidx, hi, List.length_append, List.range_add]
      simp [logInfos, Function.comp_def, Nat.add_assoc]
    · intro l hmem
      rcases List.mem_append.mp hmem with here | later
      · obtain ⟨⟨log, k⟩, hk, rfl⟩ := List.mem_map.mp here
        exact ⟨rfl, 0, tx, receipt, rfl, rfl, mapError_ok_iff.mp hh,
          List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hk)⟩
      · obtain ⟨hb, k, t, rec, heq, hp, hh, hl⟩ := hm l later
        exact ⟨hb, k + 1, t, rec, by omega, by simpa using hp, hh, hl⟩

/-- The log objects cover every stored log in order and number them across the block.

Each object names the block and the transaction that wrote that log, including frame transactions.
-/
theorem receiptLogs_eq_ok {r : BlockRecord} {logs : List LogInfo}
    (h : r.receiptLogs = .ok logs) :
    logs.map (·.log) = r.receipts.flatMap (·.2.logs) ∧
      logs.map (·.logIndex) = List.range logs.length ∧
      ∀ l ∈ logs, l.blockHash = r.hash ∧ ∃ tx receipt,
        r.block.transactions[l.transactionIndex]? = some tx ∧
        r.receipts[l.transactionIndex]?.map Prod.snd = some receipt ∧
        transactionHash tx = .ok l.transactionHash ∧ l.log ∈ receipt.logs := by
  unfold receiptLogs at h
  split at h
  · rename_i hl
    obtain ⟨heq, hi, hm⟩ := receiptLogsFrom_eq_ok h
    refine ⟨?_, by simpa using hi, fun l hmem => ?_⟩
    · have hs := List.map_snd_zip (l₁ := r.block.transactions) (l₂ := r.receipts.map (·.2))
        (by simp [hl])
      rw [heq]
      simpa only [List.flatMap_map] using congrArg (List.flatMap (fun p => p.logs)) hs
    · obtain ⟨hb, k, tx, receipt, hk, hp, hh, hr⟩ := hm l hmem
      obtain ⟨htx, hrec⟩ := List.getElem?_zip_eq_some.mp hp
      exact ⟨hb, tx, receipt, by simpa [hk] using htx, by simpa [hk] using hrec, hh, hr⟩
  · cases h

/-- The logs of one transaction are those that name its index, with the count of earlier logs. -/
private theorem receiptLogsFrom_filter {r : BlockRecord} :
    ∀ {index firstLog : Nat} {pairs : List (Transaction × Receipt r.fork)} {logs : List LogInfo},
      r.receiptLogsFrom index firstLog pairs = .ok logs →
      ∀ {k : Nat} {tx : Transaction} {receipt : Receipt r.fork}, pairs[k]? = some (tx, receipt) →
        ∃ hash, transactionHash tx = .ok hash ∧
          logs.filter (·.transactionIndex == index + k) = r.logInfos (index + k)
            (firstLog + (((pairs.map (·.2)).take k).map (·.logs.length)).sum) hash receipt.logs
  | _, _, [], _, _, _, _, _, hp => by simp at hp
  | index, firstLog, (tx₀, receipt₀) :: rest, logs, h, k, tx, receipt, hp => by
    simp only [receiptLogsFrom] at h
    obtain ⟨hash₀, hh₀, h⟩ := bind_ok_iff.mp h
    obtain ⟨more, hmore, h⟩ := bind_ok_iff.mp h
    cases Except.ok.inj h
    have hidx : ∀ l ∈ r.logInfos index firstLog hash₀ receipt₀.logs,
        l.transactionIndex = index := by
      intro l hl
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hl
      rfl
    have hmoreIdx := (receiptLogsFrom_eq_ok hmore).2.2
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨hash₀, mapError_ok_iff.mp hh₀, ?_⟩
      -- The later logs name later transactions.
      rw [List.filter_append, List.filter_eq_self.mpr (fun l hl => by simp [hidx l hl]),
        List.filter_eq_nil_iff.mpr (fun l hl => by
          obtain ⟨-, j, -, -, hj, -⟩ := hmoreIdx l hl
          simp only [hj, beq_iff_eq]
          omega)]
      simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at hp
      obtain ⟨hash, hh, heq⟩ := receiptLogsFrom_filter hmore hp
      refine ⟨hash, hh, ?_⟩
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun l hl => by simp [hidx l hl])]
      rw [show index + 1 + k = index + (k + 1) by omega] at heq
      simpa [Nat.add_assoc] using heq

/-- The log objects that name a transaction are the logs of its receipt, in order.

They are numbered after the logs of the earlier receipts, frame receipts included. -/
theorem receiptLogs_filter {r : BlockRecord} {logs : List LogInfo} {k : Nat} {tx : Transaction}
    {receipt : Receipt r.fork} (h : r.receiptLogs = .ok logs)
    (htx : r.block.transactions[k]? = some tx) (hr : r.receipts[k]?.map Prod.snd = some receipt) :
    ∃ hash, transactionHash tx = .ok hash ∧
      logs.filter (·.transactionIndex == k) = r.logInfos k (r.logsBefore k) hash receipt.logs := by
  unfold receiptLogs at h
  split at h
  · rename_i hlen
    obtain ⟨⟨tag, stored⟩, hp, hs⟩ := Option.map_eq_some_iff.mp hr
    cases hs
    have hpair : (r.block.transactions.zip (r.receipts.map (·.2)))[k]? = some (tx, stored) := by
      simp [List.getElem?_zip_eq_some, htx, hp]
    obtain ⟨hash, hh, hfilter⟩ := receiptLogsFrom_filter h hpair
    rw [Nat.zero_add, Nat.zero_add, List.map_snd_zip (by simp [hlen])] at hfilter
    refine ⟨hash, hh, ?_⟩
    rw [hfilter]
    simp [logsBefore, List.map_take, Function.comp_def]
  · cases h

/-- When each transaction has a hash, the logs of the paired receipts have objects. -/
private theorem exists_receiptLogsFrom {r : BlockRecord} (index firstLog : Nat)
    (pairs : List (Transaction × Receipt r.fork))
    (hh : ∀ p ∈ pairs, ∃ hash, transactionHash p.1 = .ok hash) :
    ∃ logs, r.receiptLogsFrom index firstLog pairs = .ok logs := by
  induction pairs generalizing index firstLog with
  | nil => exact ⟨[], rfl⟩
  | cons p pairs ih =>
    obtain ⟨tx, receipt⟩ := p
    obtain ⟨hash, hhash⟩ := hh _ List.mem_cons_self
    obtain ⟨tail, ht⟩ := ih (index + 1) (firstLog + receipt.logs.length)
      (fun p hp => hh p (List.mem_cons_of_mem _ hp))
    exact ⟨_, by
      simp only [receiptLogsFrom, hhash, ht, bind, Except.bind]
      rfl⟩

/-- The receipt objects of a block are built exactly when two conditions hold.

- The block has as many receipts as transactions, and none is a frame receipt.
- Each transaction has a hash, and its signature names a sender at the fork of the block.

Creations add no condition: each nonce is below `2^256`, so its address is always computed. -/
theorem exists_receiptInfos_eq_ok_iff {r : BlockRecord} {config : ChainConfig} :
    (∃ infos, r.receiptInfos config = .ok infos) ↔
      r.block.transactions.length = r.receipts.length ∧
        (∀ p ∈ r.receipts, p.2.isFrame = false) ∧ ∀ tx ∈ r.block.transactions,
        (∃ sender, recoverSender r.fork tx = .ok sender) ∧
          ∃ hash, transactionHash tx = .ok hash := by
  constructor
  · rintro ⟨infos, h⟩
    obtain ⟨hlen, hl, hall⟩ := receiptInfos_eq_ok h
    refine ⟨hl, fun p hp => ?_, fun tx htx => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨tx, receipt, -, hrk, hri⟩ := hall k (by omega)
      rw [List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hrk
      rw [hrk]
      unfold receiptInfo at hri
      obtain ⟨_, hout, -⟩ := bind_ok_iff.mp hri
      cases receipt <;> simp_all [Receipt.isFrame, receiptOutcome]
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htx
    obtain ⟨tx, receipt, htx', -, hri⟩ := hall k (by omega)
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at htx'
    subst htx'
    obtain ⟨ti, hti, -⟩ := receiptInfo_transactionInfo hri
    obtain ⟨sender, hash, hs, hh, -⟩ := transactionInfo_eq_ok.mp hti
    exact ⟨⟨sender, hs⟩, hash, hh⟩
  · rintro ⟨hl, hrs, hall⟩
    unfold receiptInfos
    simp only [hl, ↓reduceIte]
    refine exists_receiptInfosFrom config 0 0 0 fun ⟨tx, receipt⟩ hp => ?_
    obtain ⟨htx, hrm⟩ := List.of_mem_zip hp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hrm
    exact ⟨hrs p hp', hall tx htx⟩

/-- The logs of some objects are numbered in order from the first log. -/
private theorem logIndex_receiptInfosFrom {r : BlockRecord} {config : ChainConfig} :
    ∀ {l : List (Transaction × Receipt r.fork)} {infos : List ReceiptInfo}
      {index before firstLog : Nat},
      r.receiptInfosFrom config index before firstLog l = .ok infos →
      (infos.flatMap (·.logs)).map (·.logIndex) =
        (List.range (l.map (·.2.logs.length)).sum).map (firstLog + ·) := by
  intro l
  induction l with
  | nil =>
    intro infos index before firstLog h
    simp only [receiptInfosFrom] at h
    cases h
    simp
  | cons x l ih =>
    intro infos index before firstLog h
    obtain ⟨tx, receipt⟩ := x
    simp only [receiptInfosFrom] at h
    obtain ⟨info, hinfo, h⟩ := bind_ok_iff.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok_iff.mp h
    have h : info :: rest = infos := by simpa [pure, Except.pure] using h
    subst h
    obtain ⟨-, -, -, -, -, -, hidx, -⟩ := receiptInfo_eq_ok hinfo
    simp only [List.flatMap_cons, List.map_append, hidx, ih hrest, List.map_cons, List.sum_cons,
      List.range_add, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp
    omega

/-- The logs of the receipt objects of a block are numbered `0, 1, 2, …` in order. -/
theorem logIndex_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    (infos.flatMap (·.logs)).map (·.logIndex) = List.range (infos.flatMap (·.logs)).length := by
  unfold receiptInfos at h
  have hl : r.block.transactions.length = r.receipts.length := by
    by_cases hl : r.block.transactions.length = r.receipts.length
    · exact hl
    · simp [hl] at h
  simp only [hl, ↓reduceIte] at h
  have := logIndex_receiptInfosFrom h
  have hlen := congrArg List.length this
  simp only [List.length_map, List.length_range] at hlen
  rw [this, ← hlen]
  simp

/-- When the cumulative gas never decreases from `before`, the gas of some objects adds up. -/
private theorem sum_gasUsed_receiptInfosFrom {r : BlockRecord} {config : ChainConfig} :
    ∀ {l : List (Transaction × Receipt r.fork)} {infos : List ReceiptInfo}
      {index before firstLog : Nat},
      r.receiptInfosFrom config index before firstLog l = .ok infos →
      (before :: l.map (·.2.cumulativeGasUsed)).Pairwise (· ≤ ·) →
      (infos.map (·.gasUsed)).sum + before =
        ((infos.map (·.cumulativeGasUsed)).getLast?).getD before := by
  intro l
  induction l with
  | nil =>
    intro infos index before firstLog h _
    simp only [receiptInfosFrom] at h
    cases h
    simp
  | cons x l ih =>
    intro infos index before firstLog h hp
    obtain ⟨tx, receipt⟩ := x
    simp only [receiptInfosFrom] at h
    obtain ⟨info, hinfo, h⟩ := bind_ok_iff.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok_iff.mp h
    have h : info :: rest = infos := by simpa [pure, Except.pure] using h
    subst h
    obtain ⟨-, -, hcum, hgas, -⟩ := receiptInfo_eq_ok hinfo
    simp only [List.map_cons, List.pairwise_cons] at hp
    have hb : before ≤ receipt.cumulativeGasUsed := hp.1 _ (List.mem_cons_self ..)
    have := ih hrest (List.pairwise_cons.mpr hp.2)
    simp only [List.map_cons, List.sum_cons, List.getLast?_cons, Option.getD_some, hcum, hgas]
    omega

/-- When the cumulative gas of the receipts never decreases, the gas of the objects adds up.

The sum is the cumulative gas of the last object, or 0 for a block without transactions. -/
theorem sum_gasUsed_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos)
    (hmono : (r.receipts.map (·.2.cumulativeGasUsed)).Pairwise (· ≤ ·)) :
    (infos.map (·.gasUsed)).sum = ((infos.map (·.cumulativeGasUsed)).getLast?).getD 0 := by
  unfold receiptInfos at h
  have hl : r.block.transactions.length = r.receipts.length := by
    by_cases hl : r.block.transactions.length = r.receipts.length
    · exact hl
    · simp [hl] at h
  simp only [hl, ↓reduceIte] at h
  have e : (r.block.transactions.zip (r.receipts.map (·.2))).map (·.2.cumulativeGasUsed) =
      r.receipts.map (·.2.cumulativeGasUsed) := by
    have := congrArg (List.map fun p : Receipt r.fork => p.cumulativeGasUsed)
      (List.map_snd_zip (l₁ := r.block.transactions) (l₂ := r.receipts.map (·.2))
        (by simp [hl]))
    simpa [List.map_map, Function.comp_def] using this
  have := sum_gasUsed_receiptInfosFrom h (by
    rw [e, List.pairwise_cons]
    exact ⟨fun _ _ => Nat.zero_le _, hmono⟩)
  simpa using this

/-- The conversion to receipt objects keeps the cumulative gas of each receipt, in order. -/
private theorem map_cumulativeGasUsed_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    infos.map (·.cumulativeGasUsed) = r.receipts.map (·.2.cumulativeGasUsed) := by
  obtain ⟨hlen, -, hall⟩ := receiptInfos_eq_ok h
  refine List.ext_getElem (by simp [hlen]) fun k hk _ => ?_
  obtain ⟨_, _, -, hrec, hinfo⟩ := hall k (by simpa using hk)
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hrec
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  rw [List.getElem_map, List.getElem_map, (receiptInfo_eq_ok hinfo).2.2.1]

/-- The gas of the receipt objects of a block is the growth of the cumulative gas of its receipts.

That is the weight of each tip in the fee history. -/
theorem map_gasUsed_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    infos.map (·.gasUsed) = r.gasUsedList := by
  obtain ⟨hlen, -, hk⟩ := receiptInfos_eq_ok h
  refine List.ext_getElem (by simp [gasUsedList, hlen]) fun k hk1 _ => ?_
  have hk' : k < infos.length := by simpa using hk1
  obtain ⟨tx, receipt, -, hrec, hinfo⟩ := hk k hk'
  rw [List.getElem_map, (receiptInfo_eq_ok hinfo).2.2.2.1]
  have hkr : k < r.receipts.length := hlen ▸ hk'
  rw [List.getElem?_eq_getElem hkr, Option.map_some, Option.some.injEq] at hrec
  subst hrec
  cases k with
  | zero => simp [gasUsedList, gasBefore]
  | succ j =>
    simp [gasUsedList, gasBefore, List.getLast?_take,
      List.getElem?_eq_getElem (show j < r.receipts.length by omega)]

/-- The receipt objects of a block report `GAS_PER_BLOB` of blob gas for each versioned hash.

Repeated hashes count, as in [Gas accounting][gas] of EIP-4844.

[gas]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting -/
theorem sum_blobGasUsed_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos)
    -- No transaction of the block is a frame transaction, whose object has no blob fields.
    (regular : ∀ tx ∈ r.block.transactions, tx.isFrame = false) :
    (infos.map fun info => (info.blob.map Prod.fst).getD 0).sum =
      GAS_PER_BLOB * r.block.blobVersionedHashes.length := by
  obtain ⟨hlen, htx, hall⟩ := receiptInfos_eq_ok h
  -- Each object reports the blob gas of its transaction, with zero for absent blob fields.
  have hgas : infos.map (fun info => (info.blob.map Prod.fst).getD 0) =
      r.block.transactions.map Transactions.calculateTotalBlobGas := by
    refine List.ext_getElem (by simp [hlen, htx]) fun k hk _ => ?_
    obtain ⟨tx, receipt, hget, -, hinfo⟩ := hall k (by simpa using hk)
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hget
    have hframe := regular tx (hget ▸ List.getElem_mem hlt)
    rw [List.getElem_map, List.getElem_map, hget, receiptInfo_blob hinfo]
    cases tx <;> first | rfl | cases hframe
  rw [hgas, Blocks.sum_calculateTotalBlobGas]

/-- The blob fees of the receipt objects of a block are their blob gas times the block's price.

Each object with blob fields carries the price per blob gas of the block. -/
theorem sum_blobFee_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    (infos.map fun info => (info.blob.map fun (used, price) => used * price).getD 0).sum =
      (infos.map fun info => (info.blob.map Prod.fst).getD 0).sum * r.blobGasPrice config := by
  rw [← sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun info hmem => ?_)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  obtain ⟨tx, _, -, -, hinfo⟩ := (receiptInfos_eq_ok h).2.2 k hk
  rw [receiptInfo_blob hinfo]
  -- A blob transaction pays the price of the block; any other type adds nothing.
  rcases tx with t | t | t | t | t
  all_goals first
    | rfl
    | simp only [Option.map_none, Option.getD_none, Nat.zero_mul]

/-- The tips of a block, as the fee history weighs them, come from its receipt objects.

Each is the effective gas price of an object minus the base fee of the block, with its gas. -/
theorem tips_eq_of_receiptInfos {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos)
    -- No transaction of the block is a frame transaction, whose tip EIP-8141 sets otherwise.
    (regular : ∀ tx ∈ r.block.transactions, tx.isFrame = false) :
    r.tips config = infos.map fun info => (info.effectiveGasPrice - r.baseFee, info.gasUsed) := by
  obtain ⟨hlen, htx, hk⟩ := receiptInfos_eq_ok h
  -- Without a frame transaction, each tip is the effective gas price minus the base fee.
  have htips : r.tips config = (r.block.transactions.map fun tx =>
      effectiveGasPrice r.baseFee tx - r.baseFee).zip r.gasUsedList := by
    unfold tips
    revert regular
    generalize r.block.transactions = txs
    generalize r.gasUsedList = gas
    intro regular
    induction txs generalizing gas with
    | nil => simp
    | cons tx txs ih =>
      cases gas with
      | nil => simp
      | cons g gas =>
        simp only [List.forall_mem_cons] at regular
        have htip : tipPerGas r.baseFee (r.blobGasPrice config) tx g =
            effectiveGasPrice r.baseFee tx - r.baseFee := by
          cases tx <;> simp_all [tipPerGas, Transaction.isFrame]
        simp [htip, ih gas regular.2]
  -- The price of each object is the effective gas price of its transaction.
  have hprice : r.block.transactions.map (fun tx => effectiveGasPrice r.baseFee tx - r.baseFee) =
      infos.map (·.effectiveGasPrice - r.baseFee) := by
    refine List.ext_getElem (by simp [hlen, htx]) fun k _ hk2 => ?_
    obtain ⟨tx, receipt, htxk, -, hinfo⟩ := hk k (by simpa using hk2)
    obtain ⟨_, htxk⟩ := List.getElem?_eq_some_iff.mp htxk
    simp [htxk, (receiptInfo_eq_ok hinfo).2.2.2.2.2.2.2.2]
  rw [htips, hprice, ← map_gasUsed_receiptInfos h, List.zip_map']

end BlockRecord

/-- From Byzantium, the outcome of a receipt is a status.

It is `true` exactly when the receipt is a success.

So the status of a receipt object is `0x1` exactly when the receipt is a success. -/
theorem outcomeOf_of_byzantium {fork : Fork} (h : .byzantium ≤ fork) (o : Outcome fork) :
    ∃ b, outcomeOf o = .inr b ∧ (b = true ↔ o = .status h true) := by
  cases o with
  | postState before root => exact absurd (Nat.lt_of_lt_of_le before h) (Nat.lt_irrefl _)
  | status since succeeded =>
    refine ⟨succeeded, rfl, ?_⟩
    cases succeeded <;> simp

/-- Before Byzantium, the outcome of a receipt is the state root after the transaction. -/
theorem outcomeOf_of_lt_byzantium {fork : Fork} (h : fork < .byzantium) (o : Outcome fork) :
    ∃ root, outcomeOf o = .inl root ∧ o = .postState h root := by
  cases o with
  | postState before root => exact ⟨root, rfl, rfl⟩
  | status since succeeded => exact absurd (Nat.lt_of_lt_of_le h since) (Nat.lt_irrefl _)

/-- The effective gas price agrees with the formula of the description, in integers. -/
theorem effectiveGasPrice_description {baseFee : Nat} {tx : Transaction}
    -- The base fee is at most the maximum fee per gas of the transaction.
    (h : baseFee ≤ tx.maxFeePerGas) :
    -- The effective gas price, as an integer, follows the type of the transaction, as below.
    (effectiveGasPrice baseFee tx : Int) = match (generalizing := false) tx with
      -- A legacy or EIP-2930 transaction pays its gas price.
      | .legacy t | .accessList t => t.gasPrice.toNat
      -- Any other transaction pays the base fee plus a priority part.
      | .feeMarket t | .blob t | .setCode t =>
        -- The first amount is the maximum fee minus the base fee.
        baseFee + min ((t.maxFeePerGas.toNat : Int) - baseFee) t.maxPriorityFeePerGas.toNat
      -- A frame transaction has no price per gas of its own here.
      | .frame _ => 0 := by
  rcases tx with t | t | t | t | t | t <;>
    simp only [Transaction.maxFeePerGas] at h <;>
    simp only [effectiveGasPrice, effectiveGasPrice.feeMarket] <;> omega

/-- A transaction that runs has its sender buy the gas first, on the block state it runs on. -/
private theorem processTransaction_buyGas {fork : Fork} {env : Evm.BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput} (h : processTransaction env block included tx = .ok out) :
    ∃ bought, buyGas env (.ofBlock block) included.sender tx = .ok bought := by
  rw [processTransaction_unfold] at h
  split at h
  · obtain ⟨_, bought, _, _, _, -, hb, -⟩ := runTransaction_eq_ok h
    exact ⟨bought, hb⟩
  · obtain ⟨_, bought, _, _, _, -, hb, -⟩ := runTransaction_eq_ok h
    exact ⟨bought, hb⟩

namespace ChainView

/-- In a valid view, the receipts of a canonical block after the lowest are those of its run. -/
private theorem Valid.receipts_run {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∃ env body txs, applyTransactions env body v.canonical[i + 1].block.transactions = .ok txs ∧
      txs.receipts = v.canonical[i + 1].receipts := by
  obtain ⟨-, result, hrun, hrec, -⟩ := hv.follows i hi
  obtain ⟨hashes, -, happly, -⟩ := Blocks.runBody_eq_ok.mp hrun
  obtain ⟨-, body, txs, -, -, htxs, hr⟩ := applyBody_receipts happly
  exact ⟨_, body, txs, htxs, hr ▸ hrec⟩

/-- The receipt lookup reads only the selected receipt and the gas and log counts before it. -/
theorem transactionReceipt_eq_ok {v : ChainView} {hash : Hash32} {info : ReceiptInfo}
    (h : v.transactionReceipt hash = .ok (some info)) :
    ∃ r tx index, v.findTransaction hash = some (r, tx, index) ∧
      r.block.transactions.length = r.receipts.length ∧
      ∃ receipt, r.receipts[index]?.map Prod.snd = some receipt ∧
        r.receiptInfo v.config index (r.gasBefore index) (r.logsBefore index) tx receipt =
          .ok info := by
  unfold transactionReceipt at h
  rcases hf : v.findTransaction hash with _ | ⟨r, tx, index⟩
  · simp [hf] at h
  simp only [hf] at h
  split at h
  · rename_i hl
    rcases hr : r.receipts[index]? with _ | ⟨tag, receipt⟩
    · simp [hr] at h
    simp only [hr] at h
    obtain ⟨_, hi, heq⟩ := map_ok_iff.mp h
    cases heq
    exact ⟨r, tx, index, rfl, hl, receipt, by simp [hr], hi⟩
  · cases h

/-- If the block has receipt objects, the lookup returns the one at the transaction's index. -/
theorem transactionReceipt_of_receiptInfos {v : ChainView} {hash : Hash32} {r : BlockRecord}
    {tx : Transaction} {index : Nat} {infos : List ReceiptInfo}
    (hf : v.findTransaction hash = some (r, tx, index)) (h : r.receiptInfos v.config = .ok infos) :
    ∃ info, infos[index]? = some info ∧ v.transactionReceipt hash = .ok (some info) := by
  obtain ⟨-, hget, -⟩ := findTransaction_some hf
  obtain ⟨hlen, hl, hall⟩ := BlockRecord.receiptInfos_eq_ok h
  have hk : index < infos.length := by
    have := (List.getElem?_eq_some_iff.mp hget).1
    omega
  obtain ⟨tx', receipt, htx, hr, hi⟩ := hall index hk
  obtain ⟨⟨tag, _⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [hget] at htx
  cases htx
  exact ⟨infos[index], List.getElem?_eq_getElem hk, by
    simp only [transactionReceipt, hf, hl, ↓reduceIte, hp, hi, map_ok]⟩

/-- The logs of a receipt object are the log objects of its block that name its transaction.

Those are the log objects that `eth_getLogs` filters, so both methods number each log alike. -/
theorem transactionReceipt_logs {v : ChainView} {hash : Hash32} {r : BlockRecord}
    {tx : Transaction} {index : Nat} {logs : List LogInfo} {info : ReceiptInfo}
    (hf : v.findTransaction hash = some (r, tx, index)) (hl : r.receiptLogs = .ok logs)
    (h : v.transactionReceipt hash = .ok (some info)) :
    info.logs = logs.filter (·.transactionIndex == index) := by
  obtain ⟨r', tx', index', hf', -, receipt, hr, hi⟩ := transactionReceipt_eq_ok h
  rw [hf] at hf'
  obtain ⟨rfl, rfl, rfl⟩ := by simpa using hf'
  obtain ⟨-, hget, -⟩ := findTransaction_some hf
  obtain ⟨hash', hh', hlogs⟩ := BlockRecord.receiptInfo_logs hi
  obtain ⟨hash'', hh'', hfilter⟩ := BlockRecord.receiptLogs_filter hl hget hr
  rw [hh'] at hh''
  cases hh''
  rw [hlogs, hfilter]

/-- The lookup of a transaction whose stored receipt is a frame receipt fails with -32603. -/
theorem transactionReceipt_of_frame {v : ChainView} {hash : Hash32} {r : BlockRecord}
    {tx : Transaction} {index : Nat} {receipt : Receipt r.fork}
    (hf : v.findTransaction hash = some (r, tx, index))
    (hl : r.block.transactions.length = r.receipts.length)
    (hr : r.receipts[index]?.map Prod.snd = some receipt) (hframe : receipt.isFrame = true) :
    v.transactionReceipt hash = .error frameReceiptError := by
  obtain ⟨⟨tag, stored⟩, hp, hs⟩ := Option.map_eq_some_iff.mp hr
  cases hs
  cases stored with
  | regular => cases hframe
  | frame =>
    simp only [transactionReceipt, hf, hl, ↓reduceIte, hp, BlockRecord.receiptInfo, receiptOutcome,
      bind, Except.bind, Functor.map, Except.map]

/-- The receipts of a block are the receipt objects of the block that the parameter names. -/
theorem blockReceipts_of_resolve {v : ChainView} {p : BlockParam} {r : BlockRecord}
    (h : v.resolve p = .ok (some r)) :
    v.blockReceipts p = some <$> r.receiptInfos v.config := by
  unfold blockReceipts
  simp [h, bind, Except.bind]

/-- In a valid view, take a canonical block after the lowest.

Each of its receipts has the Bloom filter of its logs. -/
theorem Valid.bloom_receipts {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) {i : Nat}
    (hi : i + 1 < v.canonical.length) :
    ∀ p : TxType × Receipt v.canonical[i + 1].fork, p ∈ v.canonical[i + 1].receipts →
      p.2.bloom = logsBloom p.2.logs := by
  obtain ⟨env, body, txs, htxs, hr⟩ := hv.receipts_run hi
  rw [← hr]
  exact (applyTransactions_receipts htxs).1

/-- In a valid view, take a canonical block after the lowest.

The cumulative gas of its receipts never decreases. -/
theorem Valid.cumulativeGasUsed_receipts {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length) :
    (v.canonical[i + 1].receipts.map (·.2.cumulativeGasUsed)).Pairwise (· ≤ ·) := by
  obtain ⟨env, body, txs, htxs, hr⟩ := hv.receipts_run hi
  rw [← hr]
  exact (applyTransactions_receipts htxs).2.1

/-- In a valid view, take a canonical block after the lowest.

Its base fee is at most the maximum fee of each of its regular transactions. -/
theorem Valid.baseFee_le_maxFeePerGas {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∀ tx ∈ v.canonical[i + 1].block.transactions,
      (v.canonical[i + 1].fork < .hegota ∨ tx.isFrame = false) →
      v.canonical[i + 1].baseFee ≤ tx.maxFeePerGas := by
  intro tx htx regular
  obtain ⟨index, hindex, hget⟩ := List.getElem_of_mem htx
  obtain ⟨hashes, -, -, before, next, -, -, -, -, hnext⟩ :=
    hv.applyTransaction_at hi (List.getElem?_eq_some_iff.mpr ⟨hindex, hget⟩) regular
  obtain ⟨txRun, -⟩ := Blocks.applyTransaction_steps hnext
  have h1 := checkInclusion_baseFee_le txRun.includedOk
  have h2 := checkInclusion_gasPrice_le txRun.includedOk
  have hbf := BlockRecord.baseFee_eq_baseFeeOf v.canonical[i + 1] v.config hashes
    none v.verifiers
  rw [hbf]
  exact Nat.le_trans h1 h2

/-- In a valid view, take a canonical block after the lowest.

Each of its receipt objects has the Bloom filter of its logs. -/
theorem Valid.logsBloom_receiptInfos {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) {infos : List ReceiptInfo}
    (h : v.canonical[i + 1].receiptInfos v.config = .ok infos) :
    ∀ info ∈ infos, info.logsBloom = logsBloom (info.logs.map (·.log)) := by
  intro info hinfo
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hinfo
  obtain ⟨-, -, hall⟩ := BlockRecord.receiptInfos_eq_ok h
  obtain ⟨tx, receipt, -, hrec, hri⟩ := hall k hk
  obtain ⟨-, -, -, -, hbloom, hlogs, -⟩ := BlockRecord.receiptInfo_eq_ok hri
  obtain ⟨p, hp, hpr⟩ := Option.map_eq_some_iff.mp hrec
  cases hpr
  rw [hbloom, hlogs]
  exact hv.bloom_receipts hi p (List.mem_of_getElem? hp)

/-- In a valid view, take a canonical block after the lowest.

The gas of its receipt objects adds up to the cumulative gas of the last one. -/
theorem Valid.sum_gasUsed {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) {i : Nat}
    (hi : i + 1 < v.canonical.length) {infos : List ReceiptInfo}
    (h : v.canonical[i + 1].receiptInfos v.config = .ok infos) :
    (infos.map (·.gasUsed)).sum = ((infos.map (·.cumulativeGasUsed)).getLast?).getD 0 :=
  BlockRecord.sum_gasUsed_receiptInfos h (hv.cumulativeGasUsed_receipts hi)

/-- Before Glamsterdam, the gas of the receipt objects adds up to the gas in the block header. -/
theorem Valid.sum_gasUsed_eq_header_of_lt_glamsterdam {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with or without the seal check.
    (hv : v.Valid checkSeal) {i : Nat}
    -- The block is canonical and comes after the lowest block in the view.
    (hi : i + 1 < v.canonical.length)
    -- The block comes before Glamsterdam: no state gas, and refunds lower the block gas.
    (hFork : v.canonical[i + 1].fork < .glamsterdam)
    -- The conversion of the block to receipt objects succeeds with `infos`.
    {infos : List ReceiptInfo} (h : v.canonical[i + 1].receiptInfos v.config = .ok infos) :
    -- The sum equals the gas in the header.
    (infos.map (·.gasUsed)).sum = v.canonical[i + 1].block.header.gasUsed := by
  obtain ⟨hst, result, hbody, hreceipts, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  -- The transition checked the same body that gave the view its receipts.
  obtain rfl : run.body = result := Except.ok.inj (run.bodyOk.symm.trans hbody)
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp hbody
  obtain ⟨body, hOutput⟩ := applyBody_steps hApply
  -- Read both the last cumulative gas and the header gas from that run.
  rw [hv.sum_gasUsed hi h, BlockRecord.map_cumulativeGasUsed_receiptInfos h, ← hreceipts,
    ← (of_outputChecks run.outputChecksOk).1, hOutput]
  exact (applyTransactions_last_cumulativeGasUsed body.txsOk).trans
    (applyTransactions_gasUsed_of_lt hFork body.txsOk).symm

/-- From Dencun, the receipt objects of a block report the blob gas in its header.

Each versioned hash counts, as in [Gas accounting][gas] of EIP-4844.

[gas]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting -/
theorem Valid.sum_blobGasUsed_eq_header {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with or without the seal check.
    (hv : v.Valid checkSeal) {i : Nat}
    -- The block is canonical and comes after the lowest block in the view.
    (hi : i + 1 < v.canonical.length)
    -- From Dencun, the header records blob gas.
    (hFork : .dencun ≤ v.canonical[i + 1].fork)
    -- The conversion of the block to receipt objects succeeds with `infos`.
    {infos : List ReceiptInfo} (h : v.canonical[i + 1].receiptInfos v.config = .ok infos)
    -- No transaction of the block is a frame transaction, whose object has no blob fields.
    (regular : ∀ tx ∈ v.canonical[i + 1].block.transactions, tx.isFrame = false) :
    -- Their blob gas adds up to the header field.
    (infos.map fun info => (info.blob.map Prod.fst).getD 0).sum =
      (v.canonical[i + 1].block.header.blobGasUsed hFork).toNat :=
  -- The transition checked the header against the same list of versioned hashes.
  (BlockRecord.sum_blobGasUsed_receiptInfos h regular).trans
    (blobGasUsed_eq_of_stateTransition hFork (hv.follows i hi).1).symm

/-- From Dencun, the blob fees of the receipt objects of a block match its header.

They add up to the blob gas in the header times the price per blob gas of the block.

The sums count every blob transaction, whatever its status. -/
theorem Valid.sum_blobFee_eq_header {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with or without the seal check.
    (hv : v.Valid checkSeal) {i : Nat}
    -- The block is canonical and comes after the lowest block in the view.
    (hi : i + 1 < v.canonical.length)
    -- From Dencun, the header records blob gas.
    (hFork : .dencun ≤ v.canonical[i + 1].fork)
    -- The conversion of the block to receipt objects succeeds with `infos`.
    {infos : List ReceiptInfo} (h : v.canonical[i + 1].receiptInfos v.config = .ok infos)
    -- No transaction of the block is a frame transaction, whose object has no blob fields.
    (regular : ∀ tx ∈ v.canonical[i + 1].block.transactions, tx.isFrame = false) :
    -- Their blob fees add up to the header's blob gas times the price per blob gas of the block.
    (infos.map fun info => (info.blob.map fun (used, price) => used * price).getD 0).sum =
      (v.canonical[i + 1].block.header.blobGasUsed hFork).toNat *
        v.canonical[i + 1].blobGasPrice v.config := by
  rw [BlockRecord.sum_blobFee_receiptInfos h, hv.sum_blobGasUsed_eq_header hi hFork h regular]

/-- In a valid view, a receipt object has the effective gas price that the description gives. -/
theorem Valid.effectiveGasPrice_receiptInfos {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- Take the position of the block before, in the canonical chain.
    {i : Nat}
    -- The block at position `i + 1` is a canonical block after the lowest.
    (hi : i + 1 < v.canonical.length)
    -- Take the receipt objects of the block.
    {infos : List ReceiptInfo}
    -- The receipt objects of that block are built.
    (h : v.canonical[i + 1].receiptInfos v.config = .ok infos)
    -- Take a position in the block, its transaction and its receipt object.
    {k : Nat} {tx : Transaction} {info : ReceiptInfo}
    -- The block has the transaction `tx` at position `k`.
    (htx : v.canonical[i + 1].block.transactions[k]? = some tx)
    -- The receipt object at position `k` is `info`.
    (hinfo : infos[k]? = some info) :
    -- As an integer, the effective gas price of the object follows the type of the transaction.
    (info.effectiveGasPrice : Int) = match (generalizing := false) tx with
      -- A legacy or access-list transaction pays its gas price.
      | .legacy t | .accessList t => t.gasPrice.toNat
      -- A fee-market, blob or set-code transaction pays the base fee of the block plus a tip.
      | .feeMarket t | .blob t | .setCode t => v.canonical[i + 1].baseFee +
          -- The tip is the smaller of the maximum fee minus the base fee and the priority fee.
          min ((t.maxFeePerGas.toNat : Int) - v.canonical[i + 1].baseFee)
            t.maxPriorityFeePerGas.toNat
      | .frame _ => 0 := by
  obtain ⟨hk', hinfo'⟩ := List.getElem?_eq_some_iff.mp hinfo
  obtain ⟨-, -, hall⟩ := BlockRecord.receiptInfos_eq_ok h
  obtain ⟨tx', receipt, htx', -, hri⟩ := hall k hk'
  rw [htx] at htx'
  cases htx'
  obtain ⟨-, -, -, -, -, -, -, -, hprice⟩ := BlockRecord.receiptInfo_eq_ok hri
  obtain ⟨ti, hti, -⟩ := BlockRecord.receiptInfo_transactionInfo hri
  obtain ⟨sender, hash, hs, -, -⟩ := BlockRecord.transactionInfo_eq_ok.mp hti
  cases hinfo'
  rw [hprice]
  -- The formula reads in integers at the base fee of the block, which is at most the maximum fee.
  exact effectiveGasPrice_description (hv.baseFee_le_maxFeePerGas hi tx (List.mem_of_getElem? htx)
    (.inr (Transactions.recoverSender_not_frame hs)))

/-- In a valid view, a sender buys the gas of a transaction at the prices of its receipt object. -/
theorem Valid.buyGas_receiptInfos {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- Take the position of the block before, in the canonical chain.
    {i : Nat}
    -- The block at position `i + 1` is a canonical block after the lowest.
    (hi : i + 1 < v.canonical.length)
    -- Take the receipt objects of the block.
    {infos : List ReceiptInfo}
    -- The receipt objects of that block are built.
    (h : v.canonical[i + 1].receiptInfos v.config = .ok infos)
    -- Take a position in the block, its transaction and its receipt object.
    {k : Nat} {tx : Transaction} {info : ReceiptInfo}
    -- The block has the transaction `tx` at position `k`.
    (htx : v.canonical[i + 1].block.transactions[k]? = some tx)
    -- The receipt object at position `k` is `info`.
    (hinfo : infos[k]? = some info) :
    -- Some hashes, a start state, a body, the output `before` and the state `bought` exist.
    ∃ hashes state body, ∃ before : BodyOutput v.canonical[i + 1].fork, ∃ bought,
      -- The hashes come from the recent blocks of the chain that the block runs on.
      recentHashes (v.chainAt i (by omega)).recent = .ok hashes ∧
      -- The start state is the state after block `i`, after the DAO transfer if it runs there.
      daoTransfer v.config v.canonical[i + 1].fork v.canonical[i + 1].block.header.number
        { preState := v.canonical[i].postState
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok state ∧
      -- The system calls at the start of the block lead from that state to `body`.
      startSystemCalls (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers)
        v.canonical[i + 1].block.header.parentHash (.init state) = .ok body ∧
      -- The run of the block reached its transaction after those before it.
      applyTransactions (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers) body
        (v.canonical[i + 1].block.transactions.take k) = .ok before ∧
      -- On the state that the transaction starts from, the sender can buy its gas.
      buyGas (blockEnvironment v.config hashes v.canonical[i + 1].block.header
          none v.verifiers)
        (.ofBlock before.block) info.sender tx = .ok bought ∧
      -- Buying lowers the balance by the gas limit times the object's effective gas price.
      (bought.getAccount info.sender).balance.toNat + tx.gas.toNat * info.effectiveGasPrice +
          -- A blob transaction adds the blob gas of the object times its price per blob gas.
          (info.blob.map fun (used, price) => used * price).getD 0 =
        -- The sum is exactly the balance of the sender before buying.
        ((State.TransactionState.ofBlock before.block).getAccount info.sender).balance.toNat := by
  obtain ⟨hk', hinfo'⟩ := List.getElem?_eq_some_iff.mp hinfo
  obtain ⟨-, -, hall⟩ := BlockRecord.receiptInfos_eq_ok h
  obtain ⟨tx', receipt, htx', -, hri⟩ := hall k hk'
  rw [htx] at htx'
  cases htx'
  rw [hinfo'] at hri
  obtain ⟨-, -, -, -, -, -, -, -, hprice⟩ := BlockRecord.receiptInfo_eq_ok hri
  have hblob := BlockRecord.receiptInfo_blob hri
  obtain ⟨ti, hti, hsender⟩ := BlockRecord.receiptInfo_transactionInfo hri
  obtain ⟨sender, hash, hs, -, hti2⟩ := BlockRecord.transactionInfo_eq_ok.mp hti
  rw [hti2] at hsender
  dsimp only at hsender
  obtain ⟨hashes, state, body, before, next, hrec, hdao, hstart, hbefore, hnext⟩ :=
    hv.applyTransaction_at hi htx (.inr (Transactions.recoverSender_not_frame hs))
  obtain ⟨txRun, -⟩ := Blocks.applyTransaction_steps hnext
  have hincs : txRun.included.sender = sender := by
    obtain ⟨run, hrun⟩ := checkInclusion_steps txRun.includedOk
    rw [hrun]
    exact Except.ok.inj (run.senderOk.symm.trans hs)
  obtain ⟨bought, hbought⟩ := processTransaction_buyGas txRun.outOk
  rw [hincs] at hbought
  rw [hsender]
  refine ⟨hashes, state, body, before, bought, hrec, hdao, hstart, hbefore, hbought, ?_⟩
  have hbase := BlockRecord.baseFee_eq_baseFeeOf v.canonical[i + 1] v.config hashes
    none v.verifiers
  have hfee : tx.gas.toNat * info.effectiveGasPrice +
      (info.blob.map fun (used, price) => used * price).getD 0 =
      tx.gas.toNat * effectiveGasPrice (baseFeeOf (blockEnvironment v.config hashes
        v.canonical[i + 1].block.header none v.verifiers)) tx +
      Transactions.calculateTotalBlobGas tx * blobGasPriceOf (blockEnvironment v.config hashes
        v.canonical[i + 1].block.header none v.verifiers) := by
    obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
    have hnf := validateTransaction_not_frame run.intrinsicGasOk
    rw [hprice, hbase, hblob]
    rcases tx with t | t | t | t | t | t
    case frame => simp [Transaction.isFrame] at hnf
    all_goals
      simp [Transactions.calculateTotalBlobGas, GAS_PER_BLOB,
        blobGasPriceOf, blockEnvironment, Evm.BlockEnvironment.blobBaseFee]
  obtain ⟨hle, hbal, -⟩ := buyGas_sender hfee hbought
  omega

/-- In a valid view, the two receipt methods agree when the block has receipt objects.

The block number of a transaction that the lookup finds resolves to that same block. -/
theorem Valid.transactionReceipt_blockReceipts {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {hash : Hash32} {r : BlockRecord} {tx : Transaction} {index : Nat}
    {infos : List ReceiptInfo} (hf : v.findTransaction hash = some (r, tx, index))
    (h : r.receiptInfos v.config = .ok infos) :
    v.blockReceipts (.number r.block.header.number) = .ok (some infos) ∧
      ∃ info, infos[index]? = some info ∧ v.transactionReceipt hash = .ok (some info) := by
  -- The lookup reads only canonical blocks, so the block is the canonical one at some height.
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (findTransaction_some hf).1
  have hres : v.resolve (.number v.canonical[i].block.header.number) =
      .ok (some v.canonical[i]) := by
    cases hb : v.byNumber v.canonical[i].block.header.number with
    | none =>
      have := List.find?_eq_none.mp hb _ (List.getElem_mem hi)
      simp at this
    | some r' =>
      obtain ⟨hmem, hnum⟩ := ChainView.resolve_number
        (v := v) (n := v.canonical[i].block.header.number) (r := r') (by simp [resolve, hb])
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [hv.number j hj, hv.number i hi] at hnum
      have : j = i := by omega
      subst this
      simp [resolve, hb]
  refine ⟨?_, transactionReceipt_of_receiptInfos hf h⟩
  rw [blockReceipts_of_resolve hres, h]
  rfl

/-- In a valid view, take a canonical block after the lowest.

It has one receipt for each of its transactions. -/
theorem Valid.length_receipts {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) {i : Nat}
    (hi : i + 1 < v.canonical.length) :
    v.canonical[i + 1].receipts.length = v.canonical[i + 1].block.transactions.length := by
  obtain ⟨env, body, txs, htxs, hr⟩ := hv.receipts_run hi
  rw [← hr]
  exact applyTransactions_receipts_length htxs

/-- In a valid view, take a canonical block after the lowest.

Before Hegotá, or when it holds no frame transaction, none of its receipts is a frame receipt. -/
theorem Valid.receipts_not_frame {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length)
    (regular : v.canonical[i + 1].fork < .hegota ∨
      ∀ tx ∈ v.canonical[i + 1].block.transactions, tx.isFrame = false) :
    ∀ p : TxType × Receipt v.canonical[i + 1].fork, p ∈ v.canonical[i + 1].receipts →
      p.2.isFrame = false := by
  obtain ⟨env, body, txs, htxs, hr⟩ := hv.receipts_run hi
  rw [← hr]
  exact applyTransactions_receipts_not_frame regular htxs

/-- In a valid view, take a canonical block after the lowest.

Each of its transactions has a hash. -/
theorem Valid.exists_transactionHash {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∀ tx ∈ v.canonical[i + 1].block.transactions, ∃ hash, transactionHash tx = .ok hash := by
  intro tx htx
  cases tx with
  -- A frame transaction uses its canonical signature hash.
  | frame f =>
    obtain ⟨sh, hsh⟩ := hv.exists_frameSignatureHash hi f htx
    exact ⟨sh, transactionHash_frame_of_signatureHash hsh⟩
  | _ =>
    obtain ⟨-, result, hrun, -⟩ := hv.follows i hi
    obtain ⟨-, -, -, hroots⟩ := Blocks.runBody_eq_ok.mp hrun
    obtain ⟨values, hvalues, -⟩ :=
      transactionsRoot_eq_ok_iff.mp (outputRoots_transactions hroots)
    obtain ⟨bytes, -, hbytes⟩ := exists_mem_of_mapM_ok hvalues htx
    exact ⟨_, by simp only [transactionHash, hbytes]; rfl⟩

/-- A canonical block after the lowest in a valid view has log objects even with frames. -/
theorem Valid.exists_receiptLogs {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∃ logs, v.canonical[i + 1].receiptLogs = .ok logs := by
  simp only [BlockRecord.receiptLogs, hv.length_receipts hi, ↓reduceIte]
  exact BlockRecord.exists_receiptLogsFrom _ _ _ fun p hp =>
    hv.exists_transactionHash hi p.1 (List.of_mem_zip hp).1

/-- In a valid view, take a canonical block after the lowest.

Its receipt objects are built.

From Hegotá, the block must hold no frame transaction, which has no receipt object yet. -/
theorem Valid.exists_receiptInfos {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length)
    (regular : v.canonical[i + 1].fork < .hegota ∨
      ∀ tx ∈ v.canonical[i + 1].block.transactions, tx.isFrame = false) :
    ∃ infos, v.canonical[i + 1].receiptInfos v.config = .ok infos :=
  BlockRecord.exists_receiptInfos_eq_ok_iff.mpr ⟨(hv.length_receipts hi).symm,
    hv.receipts_not_frame hi regular, fun tx htx =>
    ⟨hv.exists_recoverSender hi tx htx (regular.imp_right fun hall => hall tx htx),
      hv.exists_transactionHash hi tx htx⟩⟩

/-- In a valid view, take a parameter that resolves to a canonical block after the lowest.

The receipts of the parameter are the receipt objects of that block, which are built.

From Hegotá, the block must hold no frame transaction, which has no object yet. -/
theorem Valid.exists_blockReceipts {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length)
    (regular : v.canonical[i + 1].fork < .hegota ∨
      ∀ tx ∈ v.canonical[i + 1].block.transactions, tx.isFrame = false) {p : BlockParam}
    (hp : v.resolve p = .ok (some v.canonical[i + 1])) :
    ∃ infos, v.canonical[i + 1].receiptInfos v.config = .ok infos ∧
      v.blockReceipts p = .ok (some infos) := by
  obtain ⟨infos, h⟩ := hv.exists_receiptInfos hi regular
  refine ⟨infos, h, ?_⟩
  rw [blockReceipts_of_resolve hp, h]
  rfl

/-- In a valid view, take a transaction that the lookup by hash finds in a canonical block.

That block needs to come after the lowest.

Its receipt is then the object at its index among the receipt objects of the block.

From Hegotá, the block must hold no frame transaction, which has no object yet. -/
theorem Valid.exists_transactionReceipt {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length)
    (regular : v.canonical[i + 1].fork < .hegota ∨
      ∀ tx ∈ v.canonical[i + 1].block.transactions, tx.isFrame = false) {hash : Hash32}
    {tx : Transaction} {index : Nat}
    (hf : v.findTransaction hash = some (v.canonical[i + 1], tx, index)) :
    ∃ infos info, v.canonical[i + 1].receiptInfos v.config = .ok infos ∧
      infos[index]? = some info ∧ v.transactionReceipt hash = .ok (some info) := by
  obtain ⟨infos, h⟩ := hv.exists_receiptInfos hi regular
  obtain ⟨info, hget, hlookup⟩ := transactionReceipt_of_receiptInfos hf h
  exact ⟨infos, info, h, hget, hlookup⟩

/-- In a valid view, the receipt at an index of a block is the one that its transaction appends.
-/
private theorem Valid.receipt_step {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) {tx : Transaction} {index : Nat}
    (htx : v.canonical[i + 1].block.transactions[index]? = some tx) :
    ∃ (env : Evm.BlockEnvironment v.canonical[i + 1].fork) (before after : BodyOutput _),
      applyBodyTransaction env index before tx = .ok after ∧
        ∀ p, after.receipts = before.receipts ++ [p] →
          v.canonical[i + 1].receipts[index]? = some p := by
  obtain ⟨hlt, htx⟩ := List.getElem?_eq_some_iff.mp htx
  obtain ⟨env, body, output, hrun, hr⟩ := hv.receipts_run hi
  -- Each step appends one receipt and leaves the earlier ones in place.
  obtain ⟨-, steps⟩ := applyTransactions_steps
    (fun a b => a.receipts <+: b.receipts) (fun _ => List.prefix_refl _)
    (fun hab hbc => hab.trans hbc)
    (fun hstep => by
      obtain ⟨_, heq, -⟩ := applyBodyTransaction_receipts hstep
      exact ⟨_, heq.symm⟩) hrun
  obtain ⟨before, next, hb, hn, rest, hrest⟩ := steps index hlt
  rw [htx] at hn
  refine ⟨env, before, next, hn, fun p hnext => ?_⟩
  -- The transactions before it appended one receipt each.
  have hlen : before.receipts.length = index := by
    rw [applyTransactions_receipts_length hb, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  rw [← hr, ← hrest, List.getElem?_append_left (by rw [hnext]; simp [hlen]), hnext,
    List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self]
  rfl

/-- In a valid view, a regular transaction found after the lowest block has a receipt object.

Other transactions in that block may be frame transactions. -/
theorem Valid.exists_transactionReceipt_of_regular {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length)
    {hash : Hash32} {tx : Transaction} {index : Nat}
    (hf : v.findTransaction hash = some (v.canonical[i + 1], tx, index))
    (regular : v.canonical[i + 1].fork < .hegota ∨ tx.isFrame = false) :
    ∃ info, v.transactionReceipt hash = .ok (some info) := by
  obtain ⟨-, hget, hhash⟩ := findTransaction_some hf
  have hs := hv.exists_recoverSender hi tx (List.mem_of_getElem? hget) regular
  obtain ⟨env, before, next, hn, hat⟩ := hv.receipt_step hi hget
  -- The selected transaction appends a regular receipt at its own index.
  obtain ⟨outcome, logs, hnext⟩ :=
    applyTransaction_receipts (applyBodyTransaction_regular hn regular).2
  let receipt := makeReceipt outcome next.cumulativeGasUsed logs
  have hp : v.canonical[i + 1].receipts[index]? = some (tx.type, receipt) := hat _ hnext
  obtain ⟨info, hinfo⟩ := BlockRecord.exists_receiptInfo (r := v.canonical[i + 1]) v.config
    index (v.canonical[i + 1].gasBefore index) (v.canonical[i + 1].logsBefore index)
    receipt rfl hs ⟨hash, hhash⟩
  exact ⟨info, by
    simp only [transactionReceipt, hf, hv.length_receipts hi, ↓reduceIte, hp, hinfo, map_ok]⟩

/-- In a valid view, the lookup of a frame transaction after the lowest block fails with -32603.

No schema of the API defines its receipt object. -/
theorem Valid.transactionReceipt_of_frame {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length)
    {hash : Hash32} {tx : Transaction} {index : Nat}
    (hf : v.findTransaction hash = some (v.canonical[i + 1], tx, index))
    (hframe : tx.isFrame = true) :
    v.transactionReceipt hash = .error frameReceiptError := by
  obtain ⟨-, hget, -⟩ := findTransaction_some hf
  obtain ⟨env, before, next, hn, hat⟩ := hv.receipt_step hi hget
  -- The selected transaction appends a frame receipt at its own index.
  rcases applyBodyTransaction_cases hn with ⟨hnf, -⟩ | ⟨frame, rfl, -, happ⟩
  · rw [hnf] at hframe
    cases hframe
  obtain ⟨included, out, -, -, -, -, -, hnext, -⟩ := applyFrameTransaction_eq_ok happ
  have hp := hat _ hnext
  exact ChainView.transactionReceipt_of_frame hf (hv.length_receipts hi).symm (by rw [hp]; rfl) rfl

end ChainView

end EthLib.Execution.Rpc
