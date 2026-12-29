module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.Rpc.Raw
public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Receipt
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
import EthLib.Execution.Proofs.Evm.Call.ContractAddress

/-!
# Proofs: the receipt objects

The receipt objects of a block follow its receipts, one for each transaction, in order.

Their logs are numbered from 0 across the block, and the lookup of one receipt keeps that number.

The receipt objects of a block are built exactly when two conditions hold.

- The block has as many receipts as transactions.
- Each transaction has a hash, and a signature that names a sender at the fork of the block.

In a valid view, the receipt objects of a canonical block after the lowest are built.

They agree with the run of that block.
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
      -- Its outcome is that of the receipt.
      info.outcome = outcomeOf receipt.outcome ∧
      -- Its effective gas price is that of the transaction at the base fee of the block.
      info.effectiveGasPrice = effectiveGasPrice r.baseFee tx := by
  unfold receiptInfo logInfos at h
  obtain ⟨ti, hti, h⟩ := bind_ok_iff.mp h
  obtain ⟨sender, hash, -, -, rfl⟩ := transactionInfo_eq_ok.mp hti
  cases hto : tx.to <;> simp only [hto] at h <;>
    obtain ⟨address, -, h⟩ := bind_ok_iff.mp h <;> cases Except.ok.inj h
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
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
    (hs : ∃ sender, recoverSender r.fork tx = .ok sender)
    (hh : ∃ hash, transactionHash tx = .ok hash) :
    ∃ info, r.receiptInfo config index before firstLog tx receipt = .ok info := by
  obtain ⟨sender, hs⟩ := hs
  obtain ⟨hash, hh⟩ := hh
  have hti := (transactionInfo_eq_ok (index := index)).mpr ⟨sender, hash, hs, hh, rfl⟩
  obtain ⟨address, ha⟩ := Evm.createAddress_ok sender (BitVec.isLt tx.nonce)
  unfold receiptInfo
  cases tx.to with
  | none =>
    simp [hti, ha, bind, Except.bind, pure, Except.pure, Functor.map, Except.map, Except.mapError]
  | some _ => simp [hti, bind, Except.bind, pure, Except.pure]

/-- From any index, receipt objects are built when each transaction has a hash and a sender. -/
private theorem exists_receiptInfosFrom {r : BlockRecord} (config : ChainConfig) :
    ∀ {l : List (Transaction × Receipt r.fork)} (index before firstLog : Nat),
      (∀ p ∈ l, (∃ sender, recoverSender r.fork p.1 = .ok sender) ∧
        ∃ hash, transactionHash p.1 = .ok hash) →
      ∃ infos, r.receiptInfosFrom config index before firstLog l = .ok infos := by
  intro l
  induction l with
  | nil => exact fun _ _ _ _ => ⟨[], by simp only [receiptInfosFrom]⟩
  | cons x l ih =>
    intro index before firstLog hl
    obtain ⟨tx, receipt⟩ := x
    obtain ⟨hs, hh⟩ := hl (tx, receipt) List.mem_cons_self
    obtain ⟨info, hinfo⟩ := exists_receiptInfo config index before firstLog receipt hs hh
    obtain ⟨infos, hinfos⟩ := ih (index + 1) receipt.cumulativeGasUsed
      (firstLog + receipt.logs.length) fun p hp => hl p (List.mem_cons_of_mem _ hp)
    exact ⟨info :: infos, by
      simp [receiptInfosFrom, hinfo, hinfos, bind, Except.bind, pure, Except.pure]⟩

/-- The receipt objects of a block are built exactly when two conditions hold.

- The block has as many receipts as transactions.
- Each transaction has a hash, and its signature names a sender at the fork of the block.

Creations add no condition: each nonce is below `2^256`, so its address is always computed. -/
theorem exists_receiptInfos_eq_ok_iff {r : BlockRecord} {config : ChainConfig} :
    (∃ infos, r.receiptInfos config = .ok infos) ↔
      r.block.transactions.length = r.receipts.length ∧ ∀ tx ∈ r.block.transactions,
        (∃ sender, recoverSender r.fork tx = .ok sender) ∧
          ∃ hash, transactionHash tx = .ok hash := by
  constructor
  · rintro ⟨infos, h⟩
    obtain ⟨hlen, hl, hall⟩ := receiptInfos_eq_ok h
    refine ⟨hl, fun tx htx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htx
    obtain ⟨tx, receipt, htx', -, hri⟩ := hall k (by omega)
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at htx'
    subst htx'
    obtain ⟨ti, hti, -⟩ := receiptInfo_transactionInfo hri
    obtain ⟨sender, hash, hs, hh, -⟩ := transactionInfo_eq_ok.mp hti
    exact ⟨⟨sender, hs⟩, hash, hh⟩
  · rintro ⟨hl, hall⟩
    unfold receiptInfos
    simp only [hl, ↓reduceIte]
    exact exists_receiptInfosFrom config 0 0 0 fun ⟨tx, _⟩ hp => hall tx (List.of_mem_zip hp).1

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
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    (infos.map fun info => (info.blob.map Prod.fst).getD 0).sum =
      GAS_PER_BLOB * r.block.blobVersionedHashes.length := by
  obtain ⟨hlen, htx, hall⟩ := receiptInfos_eq_ok h
  -- Each object reports the blob gas of its transaction, with zero for absent blob fields.
  have hgas : infos.map (fun info => (info.blob.map Prod.fst).getD 0) =
      r.block.transactions.map Transactions.calculateTotalBlobGas := by
    refine List.ext_getElem (by simp [hlen, htx]) fun k hk _ => ?_
    obtain ⟨tx, receipt, hget, -, hinfo⟩ := hall k (by simpa using hk)
    obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hget
    rw [List.getElem_map, List.getElem_map, hget, receiptInfo_blob hinfo]
    cases tx <;> rfl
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
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) :
    r.tips = infos.map fun info => (info.effectiveGasPrice - r.baseFee, info.gasUsed) := by
  obtain ⟨hlen, htx, hk⟩ := receiptInfos_eq_ok h
  -- The price of each object is the effective gas price of its transaction.
  have hprice : r.block.transactions.map (fun tx => effectiveGasPrice r.baseFee tx - r.baseFee) =
      infos.map (·.effectiveGasPrice - r.baseFee) := by
    refine List.ext_getElem (by simp [hlen, htx]) fun k _ hk2 => ?_
    obtain ⟨tx, receipt, htxk, -, hinfo⟩ := hk k (by simpa using hk2)
    obtain ⟨_, htxk⟩ := List.getElem?_eq_some_iff.mp htxk
    simp [htxk, (receiptInfo_eq_ok hinfo).2.2.2.2.2.2.2.2]
  rw [tips, hprice, ← map_gasUsed_receiptInfos h, List.zip_map']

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
        -- The priority part is the least of the two amounts below.
        baseFee + min
          -- The first amount is the maximum fee minus the base fee.
          ((t.maxFeePerGas.toNat : Int) - baseFee)
          -- The second amount is the maximum priority fee.
          t.maxPriorityFeePerGas.toNat := by
  rcases tx with t | t | t | t | t <;>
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

/-- A transaction that enters the body adds one receipt, and its logs to those of the body. -/
private theorem applyTransaction_logs {fork : Fork} {env : Evm.BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction}
    (h : applyTransaction env index before tx = .ok after) :
    ∃ outcome logs, after.receipts =
      before.receipts ++ [(tx.type, makeReceipt outcome after.cumulativeGasUsed logs)] ∧
      after.logs = before.logs ++ logs := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  exact ⟨txRun.outcome, txRun.out.logs.toList, rfl, rfl⟩

/-- The logs of the receipts of the transactions of a body are the logs of the body. -/
theorem applyTransactions_logs {fork : Fork} {env : Evm.BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    -- The transactions run from `body` to `output`.
    (h : applyTransactions env body transactions = .ok output) :
    output.receipts.flatMap (·.2.logs) = output.logs := by
  obtain ⟨hR, -⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork =>
      a.receipts.flatMap (·.2.logs) = a.logs → b.receipts.flatMap (·.2.logs) = b.logs)
    (fun _ => id) (fun h₁ h₂ x => h₂ (h₁ x))
    (fun {index before after tx} hstep hinv => by
      obtain ⟨outcome, logs, hr, hl⟩ := applyTransaction_logs hstep
      rw [hr, hl, List.flatMap_append, hinv]
      simp [makeReceipt]) h
  exact hR rfl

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

/-- The receipt of a transaction is the object at its index among those of its block. -/
theorem transactionReceipt_eq_ok {v : ChainView} {hash : Hash32} {info : ReceiptInfo}
    (h : v.transactionReceipt hash = .ok (some info)) :
    ∃ r tx index infos, v.findTransaction hash = some (r, tx, index) ∧
      r.receiptInfos v.config = .ok infos ∧ infos[index]? = some info := by
  unfold transactionReceipt at h
  rcases hf : v.findTransaction hash with _ | ⟨r, tx, index⟩
  · simp [hf] at h
  · simp only [hf] at h
    obtain ⟨infos, hinfos, h⟩ := bind_ok_iff.mp h
    exact ⟨r, tx, index, infos, rfl, hinfos, by simpa [pure, Except.pure] using h⟩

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

Its base fee is at most the maximum fee of each of its transactions. -/
theorem Valid.baseFee_le_maxFeePerGas {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∀ tx ∈ v.canonical[i + 1].block.transactions,
      v.canonical[i + 1].baseFee ≤ tx.maxFeePerGas := by
  intro tx htx
  obtain ⟨index, hindex, hget⟩ := List.getElem_of_mem htx
  obtain ⟨hashes, -, -, before, next, -, -, -, -, hnext⟩ :=
    hv.applyTransaction_at hi (List.getElem?_eq_some_iff.mpr ⟨hindex, hget⟩)
  obtain ⟨txRun, -⟩ := Blocks.applyTransaction_steps hnext
  have h1 := checkInclusion_baseFee_le txRun.includedOk
  have h2 := checkInclusion_gasPrice_le txRun.includedOk
  have hbf := BlockRecord.baseFee_eq_baseFeeOf v.canonical[i + 1] v.config hashes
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

/-- From Glamsterdam, the header gas plus the smaller gas total is the receipt gas plus the excesses.

The receipt objects do not show the counts or the excesses. -/
theorem Valid.header_gasUsed_add_min_eq_sum_of_glamsterdam {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with or without the seal check.
    (hv : v.Valid checkSeal) {i : Nat}
    -- The block is canonical and comes after the lowest block in the view.
    (hi : i + 1 < v.canonical.length)
    -- The header counts the larger of execution gas and state gas.
    (hFork : .glamsterdam ≤ v.canonical[i + 1].fork)
    -- The block gives these receipt objects.
    {infos : List ReceiptInfo} (h : v.canonical[i + 1].receiptInfos v.config = .ok infos) :
    -- Take that canonical record.
    let r := v.canonical[i + 1]
    -- The recent hashes come from the chain up to the parent.
    ∃ hashes, recentHashes (v.chainAt i (by omega)).recent = .ok hashes ∧
      -- The body runs from the parent's state with no overrides.
      let env := blockEnvironment v.config hashes r.block.header
      ∃ run : ApplyBodyRun v.config env r.block
        { preState := v.canonical[i].postState, accountWrites := ∅, storageWrites := ∅,
          codeWrites := ∅, storageClears := ∅ } {},
        -- The run gives the receipts of the record.
        run.txs.receipts = r.receipts ∧
        -- Its larger count is the gas in the header.
        run.txs.gas.gasUsed = r.block.header.gasUsed ∧
        -- Each transaction contributes the excess of its two counts over the sender's gas.
        ∃ excesses, GasExcesses env run.started r.block.transactions excesses ∧
          -- Adding the smaller total to the header gas gives the sum of both totals.
          r.block.header.gasUsed + min run.txs.gas.execution run.txs.gas.state =
            (infos.map (·.gasUsed)).sum + excesses.sum := by
  obtain ⟨hst, result, hbody, hreceipts, -⟩ := hv.follows i hi
  obtain ⟨transition, -⟩ := stateTransition_steps hst
  -- The header check and the view read the same body result.
  obtain rfl : transition.body = result := Except.ok.inj (transition.bodyOk.symm.trans hbody)
  obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp hbody
  obtain ⟨run, hOutput⟩ := applyBody_steps hApply
  have hHeader := (of_outputChecks transition.outputChecksOk).1
  rw [hOutput] at hHeader hreceipts
  obtain ⟨excesses, hRuns, hSum⟩ :=
    applyTransactions_gas_eq_cumulativeGasUsed_add_excesses hFork run.txsOk
  refine ⟨hashes, hHashes, run, hreceipts, hHeader, excesses, hRuns, ?_⟩
  -- The receipt objects sum to the cumulative gas of the last receipt, zero with none.
  have hPaid : (infos.map (·.gasUsed)).sum = run.txs.cumulativeGasUsed := by
    rw [hv.sum_gasUsed hi h, BlockRecord.map_cumulativeGasUsed_receiptInfos h, ← hreceipts]
    -- The goal names the run through its result, so state the lemma before closing it.
    have hLast := applyTransactions_last_cumulativeGasUsed run.txsOk
    exact hLast
  rw [hPaid, ← hSum, ← hHeader]
  change max run.txs.gas.execution run.txs.gas.state + _ = _
  omega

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
    {infos : List ReceiptInfo} (h : v.canonical[i + 1].receiptInfos v.config = .ok infos) :
    -- Their blob gas adds up to the header field.
    (infos.map fun info => (info.blob.map Prod.fst).getD 0).sum =
      (v.canonical[i + 1].block.header.blobGasUsed hFork).toNat :=
  -- The transition checked the header against the same list of versioned hashes.
  (BlockRecord.sum_blobGasUsed_receiptInfos h).trans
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
    {infos : List ReceiptInfo} (h : v.canonical[i + 1].receiptInfos v.config = .ok infos) :
    -- Their blob fees add up to the header's blob gas times the price per blob gas of the block.
    (infos.map fun info => (info.blob.map fun (used, price) => used * price).getD 0).sum =
      (v.canonical[i + 1].block.header.blobGasUsed hFork).toNat *
        v.canonical[i + 1].blobGasPrice v.config := by
  rw [BlockRecord.sum_blobFee_receiptInfos h, hv.sum_blobGasUsed_eq_header hi hFork h]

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
            t.maxPriorityFeePerGas.toNat := by
  obtain ⟨hk', hinfo'⟩ := List.getElem?_eq_some_iff.mp hinfo
  obtain ⟨-, -, hall⟩ := BlockRecord.receiptInfos_eq_ok h
  obtain ⟨tx', receipt, htx', -, hri⟩ := hall k hk'
  rw [htx] at htx'
  cases htx'
  obtain ⟨-, -, -, -, -, -, -, -, hprice⟩ := BlockRecord.receiptInfo_eq_ok hri
  cases hinfo'
  rw [hprice]
  -- The formula reads in integers at the base fee of the block, which is at most the maximum fee.
  exact effectiveGasPrice_description (hv.baseFee_le_maxFeePerGas hi tx (List.mem_of_getElem? htx))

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
      startSystemCalls (blockEnvironment v.config hashes v.canonical[i + 1].block.header)
        v.canonical[i + 1].block.header.parentHash (.init state) = .ok body ∧
      -- The run of the block reached its transaction after those before it.
      applyTransactions (blockEnvironment v.config hashes v.canonical[i + 1].block.header) body
        (v.canonical[i + 1].block.transactions.take k) = .ok before ∧
      -- On the state that the transaction starts from, the sender can buy its gas.
      buyGas (blockEnvironment v.config hashes v.canonical[i + 1].block.header)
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
    hv.applyTransaction_at hi htx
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
  have hfee : tx.gas.toNat * info.effectiveGasPrice +
      (info.blob.map fun (used, price) => used * price).getD 0 =
      tx.gas.toNat * effectiveGasPrice (baseFeeOf (blockEnvironment v.config hashes
        v.canonical[i + 1].block.header)) tx +
      Transactions.calculateTotalBlobGas tx * blobGasPriceOf (blockEnvironment v.config hashes
        v.canonical[i + 1].block.header) := by
    rw [hprice, hbase, hblob]
    rcases tx with t | t | t | t | t <;>
      simp [Transactions.calculateTotalBlobGas, GAS_PER_BLOB,
        blobGasPriceOf, blockEnvironment, Evm.BlockEnvironment.blobBaseFee]
  obtain ⟨hle, hbal, -⟩ := buyGas_sender hfee hbought
  omega

/-- In a valid view, take a transaction that a lookup finds.

Its receipt is the object at its index among the receipts of the number of its block. -/
theorem Valid.transactionReceipt_blockReceipts {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {hash : Hash32} {r : BlockRecord} {tx : Transaction} {index : Nat}
    {info : ReceiptInfo} (hf : v.findTransaction hash = some (r, tx, index))
    (h : v.transactionReceipt hash = .ok (some info)) :
    ∃ infos, v.blockReceipts (.number r.block.header.number) = .ok (some infos) ∧
      infos[index]? = some info := by
  -- The lookup reads only canonical blocks, so the block is the canonical one at some height.
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (findTransaction_some hf).1
  obtain ⟨r, tx', index', infos, hf', hinfos, hget⟩ := transactionReceipt_eq_ok h
  rw [hf] at hf'
  obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hf'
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
  refine ⟨infos, ?_, hget⟩
  rw [blockReceipts_of_resolve hres, hinfos]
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

Each of its transactions has a hash. -/
theorem Valid.exists_transactionHash {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∀ tx ∈ v.canonical[i + 1].block.transactions, ∃ hash, transactionHash tx = .ok hash := by
  intro tx htx
  obtain ⟨-, result, hrun, -⟩ := hv.follows i hi
  obtain ⟨-, -, -, hroots⟩ := Blocks.runBody_eq_ok.mp hrun
  obtain ⟨values, hvalues, -⟩ := transactionsRoot_eq_ok_iff.mp (outputRoots_transactions hroots)
  obtain ⟨bytes, -, hbytes⟩ := exists_mem_of_mapM_ok hvalues htx
  exact ⟨_, by simp only [transactionHash, hbytes, bind, Except.bind, pure, Except.pure]; rfl⟩

/-- In a valid view, take a canonical block after the lowest.

Its receipt objects are built. -/
theorem Valid.exists_receiptInfos {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∃ infos, v.canonical[i + 1].receiptInfos v.config = .ok infos :=
  BlockRecord.exists_receiptInfos_eq_ok_iff.mpr ⟨(hv.length_receipts hi).symm, fun tx htx =>
    ⟨hv.exists_recoverSender hi tx htx, hv.exists_transactionHash hi tx htx⟩⟩

/-- In a valid view, take a parameter that resolves to a canonical block after the lowest.

The receipts of the parameter are the receipt objects of that block, which are built. -/
theorem Valid.exists_blockReceipts {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) {p : BlockParam}
    (hp : v.resolve p = .ok (some v.canonical[i + 1])) :
    ∃ infos, v.canonical[i + 1].receiptInfos v.config = .ok infos ∧
      v.blockReceipts p = .ok (some infos) := by
  obtain ⟨infos, h⟩ := hv.exists_receiptInfos hi
  refine ⟨infos, h, ?_⟩
  rw [blockReceipts_of_resolve hp, h]
  rfl

/-- In a valid view, take a transaction that the lookup by hash finds in a canonical block.

That block needs to come after the lowest.

Its receipt is then the object at its index among the receipt objects of the block. -/
theorem Valid.exists_transactionReceipt {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {i : Nat} (hi : i + 1 < v.canonical.length) {hash : Hash32}
    {tx : Transaction} {index : Nat}
    (hf : v.findTransaction hash = some (v.canonical[i + 1], tx, index)) :
    ∃ infos info, v.canonical[i + 1].receiptInfos v.config = .ok infos ∧
      infos[index]? = some info ∧ v.transactionReceipt hash = .ok (some info) := by
  obtain ⟨infos, h⟩ := hv.exists_receiptInfos hi
  obtain ⟨-, hget, -⟩ := findTransaction_some hf
  obtain ⟨hlen, hl, -⟩ := BlockRecord.receiptInfos_eq_ok h
  have hk : index < infos.length := by
    have := (List.getElem?_eq_some_iff.mp hget).1
    omega
  refine ⟨infos, infos[index], h, List.getElem?_eq_getElem hk, ?_⟩
  simp [transactionReceipt, hf, h, bind, Except.bind, pure, Except.pure,
    List.getElem?_eq_getElem hk]

end ChainView

end EthLib.Execution.Rpc
