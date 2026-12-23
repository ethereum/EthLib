module

public import EthLib.Execution.Rpc.Fees
public import EthLib.Execution.Proofs.Rpc.View
public import EthLib.Execution.Proofs.Transactions.FrameFees
import EthLib.Base.Proofs.ChainConfig.Basic
import EthLib.Base.Proofs.ListChain

/-!
# Proofs: the fee history

A fee history lists the base fees, gas ratios and rewards of its blocks.

`eth_baseFee` gives the last base fee of the history of the head alone.

In a valid view from London on, the last base fee of a history is the next block's.

That is the base fee in the header of the next canonical block.

The last blob base fee is also the next block's, when the history gives its fork and blob schedule.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.FrameTransactions (FrameTransaction)
open EthLib.Execution.Transactions
  (Transaction FrameFees effectiveGasPrice frameDisbursement frameDisbursement_priorityFee_maxFee
    frameFees)

namespace ChainView

/-- The fork of the block after a block is never before the fork of the block, at any time. -/
private theorem forkAfter_ge (r : BlockRecord) (config : ChainConfig) (time : Nat) :
    r.fork ≤ r.forkAfter config time := by
  unfold BlockRecord.forkAfter
  split
  · split
    · assumption
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- A fee history succeeds exactly when its percentiles strictly increase. -/
theorem feeHistory_eq_ok {v : ChainView} {count : Nat} {newest : BlockParam}
    -- Take the reward percentiles and a fee history.
    {ps : List Percentile} {h : FeeHistory} :
    -- The request gives the history `h` exactly when the facts below hold.
    v.feeHistory count newest ps = .ok h ↔
      -- The node holds the newest block, as `last`.
      isChain Percentile.lt ps = true ∧ ∃ last, v.resolve newest = .ok (some last) ∧
        -- The oldest block is the number of the first block, or the one after `last`.
        h = { oldestBlock := ((v.feeHistoryBlocks count last).head?.map
                (·.block.header.number)).getD (last.block.header.number + 1)
              -- The base fees are those of the blocks, then the next one after `last`.
              baseFeePerGas :=
                (v.feeHistoryBlocks count last).map (·.baseFee) ++ [last.nextBaseFee v.config]
              -- The blob base fees are those of the blocks, then the next one after `last`.
              baseFeePerBlobGas := (v.feeHistoryBlocks count last).map (·.blobGasPrice v.config) ++
                [last.nextBlobBaseFee v.config]
              -- The gas ratios pair the gas used of each block with its gas limit.
              gasUsedRatio := (v.feeHistoryBlocks count last).map
                fun r => (r.block.header.gasUsed, r.block.header.gasLimit)
              -- The blob gas ratios are those of the blocks.
              blobGasUsedRatio := (v.feeHistoryBlocks count last).map (·.blobGasRatio v.config)
              -- The rewards are absent with no percentile, else those of each block at `ps`.
              reward := if ps.isEmpty then none
                else some ((v.feeHistoryBlocks count last).map (·.rewards v.config ps)) } := by
  unfold feeHistory
  cases hp : isChain Percentile.lt ps <;> cases hr : v.resolve newest with
  | error e => simp [bind, Except.bind, throw, throwThe, MonadExcept.throw]
  | ok o =>
    cases o <;> simp [bind, Except.bind, throw, throwThe, MonadExcept.throw, pure, Except.pure] <;>
      exact eq_comm

/-- The base fee of each block of a history is that of its header, or 0 before London.

The last base fee is the one that the header rule gives to the next block, or 0 before London. -/
theorem feeHistory_baseFeePerGas {v : ChainView} {count : Nat} {newest : BlockParam}
    {ps : List Percentile} {h : FeeHistory} {last : BlockRecord}
    (hok : v.feeHistory count newest ps = .ok h) (hlast : v.resolve newest = .ok (some last)) :
    h.baseFeePerGas = (v.feeHistoryBlocks count last).map
        (fun r => if hl : .london ≤ r.fork then r.block.header.baseFeePerGas hl else 0) ++
      [if .london ≤ last.feeHistoryFork v.config then expectedBaseFeeAcross last.block.header
        else 0] := by
  obtain ⟨-, last', hr, rfl⟩ := feeHistory_eq_ok.mp hok
  rw [hlast] at hr
  cases hr
  rfl

/-- The lists of base fees of a history have one more entry than its list of gas ratios. -/
theorem feeHistory_length {v : ChainView} {count : Nat} {newest : BlockParam}
    {ps : List Percentile} {h : FeeHistory} (hok : v.feeHistory count newest ps = .ok h) :
    h.baseFeePerGas.length = h.gasUsedRatio.length + 1 ∧
      h.baseFeePerBlobGas.length = h.gasUsedRatio.length + 1 ∧
      h.blobGasUsedRatio.length = h.gasUsedRatio.length := by
  obtain ⟨-, last, -, rfl⟩ := feeHistory_eq_ok.mp hok
  simp

/-- `eth_baseFee` gives the last base fee of the history of the head alone, with no percentile. -/
theorem baseFee_eq_feeHistory (v : ChainView) :
    (v.feeHistory 1 (.tag .latest) []).map (·.baseFeePerGas.getLast?) = .ok (some v.baseFee) := by
  rw [feeHistory_eq_ok.mpr ⟨rfl, v.head, rfl, rfl⟩]
  simp [baseFee, Except.map]

/-- `eth_blobBaseFee` gives the last blob base fee of any history requested at `latest`. -/
theorem blobBaseFee_eq_feeHistory {v : ChainView} {count : Nat} {ps : List Percentile}
    {h : FeeHistory} (hok : v.feeHistory count (.tag .latest) ps = .ok h) :
    h.baseFeePerBlobGas.getLast? = some v.blobBaseFee := by
  obtain ⟨-, last, hr, rfl⟩ := feeHistory_eq_ok.mp hok
  cases hr
  simp [blobBaseFee]

/-- In a valid view, take a canonical block that is not the head.

Let the next block and the fork that the history gives it both be from London on.

The header rule gives the next block the base fee in the header of that next block. -/
theorem Valid.nextBaseFee {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) {i : Nat}
    (hi : i + 1 < v.canonical.length) (hNext : .london ≤ v.canonical[i].feeHistoryFork v.config)
    (hl1 : .london ≤ v.canonical[i + 1].fork) :
    -- This holds for the first London block too, which takes the initial base fee.
    v.canonical[i].nextBaseFee v.config = v.canonical[i + 1].baseFee := by
  obtain ⟨hst, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  obtain ⟨parent, hlast, _hFork, hch⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  rw [chainAt_getLast] at hlast
  cases hlast
  have hbf := (checkHeaderWithoutSeal_eq_ok_iff.mp hch).2.2.2.2.2.1 hl1
  simp only [BlockRecord.nextBaseFee, BlockRecord.baseFee, hNext, hl1, ↓reduceIte, ↓reduceDIte,
    hbf]
  rfl

/-- In a valid view, the block after a canonical block from London on is from London on.

So is the fork that the history gives it. -/
theorem Valid.london_le_next {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) {i : Nat}
    (hi : i + 1 < v.canonical.length) (hLondon : .london ≤ v.canonical[i].fork) :
    .london ≤ v.canonical[i].feeHistoryFork v.config ∧ .london ≤ v.canonical[i + 1].fork := by
  obtain ⟨hst, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  obtain ⟨parent, hlast, hFork, -⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  rw [chainAt_getLast] at hlast
  cases hlast
  exact ⟨Nat.le_trans hLondon (forkAfter_ge _ _ _), Nat.le_trans hLondon hFork⟩

/-- In a valid view, the last blob base fee of a history is the blob base fee of the next block. -/
theorem Valid.nextBlobBaseFee {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- The canonical block at `i` is not the head.
    {i : Nat} (hi : i + 1 < v.canonical.length)
    -- The fork that the history gives the next block is the fork of the next block.
    (hFork : v.canonical[i].feeHistoryFork v.config = v.canonical[i + 1].fork)
    -- The blob schedule of the chain at the next number is the same at both block times.
    (hSched : v.config.blobScheduleAt v.canonical[i + 1].block.header.number
        v.canonical[i].block.header.timestamp.toNat =
      v.config.blobScheduleAt v.canonical[i + 1].block.header.number
        v.canonical[i + 1].block.header.timestamp.toNat) :
    -- The blob base fee that the history gives after block `i` is that of the next block.
    v.canonical[i].nextBlobBaseFee v.config = v.canonical[i + 1].blobGasPrice v.config := by
  -- Before Dencun, both fees are 0.
  by_cases hd : .dencun ≤ v.canonical[i + 1].fork
  rotate_left
  · simp [BlockRecord.nextBlobBaseFee, BlockRecord.blobGasPrice, hFork, hd,
      Transactions.blobGasPriceOf]
  obtain ⟨hst, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  obtain ⟨parent, hlast, _hFork, hch⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  rw [chainAt_getLast] at hlast
  cases hlast
  have hcheck := checkHeaderWithoutSeal_eq_ok_iff.mp hch
  have hParis : .paris ≤ v.canonical[i + 1].fork := Nat.le_trans (by decide) hd
  have hLondon : .london ≤ v.canonical[i].fork := hcheck.1 hParis
  have hex := hcheck.2.2.1 hd hLondon
  have hNum : v.canonical[i + 1].block.header.number = v.canonical[i].block.header.number + 1 :=
    hcheck.2.2.2.2.2.2.2.1
  unfold BlockRecord.nextBlobBaseFee BlockRecord.blobGasPrice
  generalize v.canonical[i].feeHistoryFork v.config = f at hFork ⊢
  subst hFork
  have hschedEq :
      Fees.BlobBaseFee.chainBlobSchedule v.config v.canonical[i + 1].fork
          (v.canonical[i].block.header.number + 1) v.canonical[i].block.header.timestamp.toNat =
        Fees.BlobBaseFee.chainBlobSchedule v.config v.canonical[i + 1].fork
          v.canonical[i + 1].block.header.number
          v.canonical[i + 1].block.header.timestamp.toNat := by
    funext h
    simp [Fees.BlobBaseFee.chainBlobSchedule, ← hNum, hSched]
  simp only [hschedEq, hd, hLondon, ↓reduceDIte, Transactions.blobGasPriceOf,
    Evm.BlockEnvironment.blobBaseFee, blockEnvironment]
  exact congrArg _ hex.symm

end ChainView

/-- A number whose binary logarithm is below `d` is below `10^d`. -/
private theorem lt_ten_pow_of_log2_lt {n d : Nat} (h : n.log2 < d) : n < 10 ^ d :=
  calc n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) h
    _ ≤ 10 ^ d := Nat.pow_le_pow_left (by decide) d

/-- The comparison of two numbers scaled by powers of 10 decides the comparison it names. -/
theorem scaledLt_eq (a x b y : Nat) : scaledLt a x b y = decide (a * 10 ^ x < b * 10 ^ y) := by
  have hpos : ∀ k, 0 < 10 ^ k := fun k => Nat.pow_pos (by decide)
  unfold scaledLt
  split
  · rename_i hyx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
    have hsplit : a * 10 ^ (y + d) = a * 10 ^ d * 10 ^ y := by rw [Nat.pow_add]; ac_rfl
    simp only [hsplit, Nat.mul_lt_mul_right (hpos y), Nat.add_sub_cancel_left]
    split
    · rename_i hb
      have := lt_ten_pow_of_log2_lt hb
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · have : b < a * 10 ^ d := Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ ha)
        simp [Nat.pos_iff_ne_zero.mp ha]; omega
    · rfl
  · rename_i hyx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_le hyx))
    have hsplit : b * 10 ^ (x + d) = b * 10 ^ d * 10 ^ x := by rw [Nat.pow_add]; ac_rfl
    simp only [hsplit, Nat.mul_lt_mul_right (hpos x), Nat.add_sub_cancel_left]
    split
    · rename_i ha
      have := lt_ten_pow_of_log2_lt ha
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · have : a < b * 10 ^ d := Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ hb)
        simp [hb, this]
    · rfl

/-- The tip at a percentile of two or more entries: the first one's, or one of the rest. -/
private theorem tipAt_cons_cons (p : Percentile) (total before tip gas : Nat) (b : Nat × Nat)
    (rest : List (Nat × Nat)) :
    tipAt p total before ((tip, gas) :: b :: rest) =
      if p.num * total ≤ (before + gas) * 100 * 10 ^ p.exponent then tip
      else tipAt p total (before + gas) (b :: rest) := by
  simp only [tipAt, scaledLt_eq, Nat.mul_one, Nat.pow_zero, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_lt]

/-- For a nonempty list and a percentile from 0 to 100, the tip ends the first prefix to reach it.

The total counts the gas before the list and the gas of every entry in the list.

The entries can be in any order. -/
theorem tipAt_eq_first_reaching {p : Percentile} {total : Nat}
    (hp : p.num ≤ 100 * 10 ^ p.exponent) :
    ∀ {before : Nat} {xs : List (Nat × Nat)}, xs ≠ [] → total = before + (xs.map Prod.snd).sum →
      ∃ (i : Nat) (hi : i < xs.length), tipAt p total before xs = xs[i].1 ∧
        p.num * total ≤ (before + ((xs.take (i + 1)).map Prod.snd).sum) * 100 * 10 ^ p.exponent ∧
        ∀ j < i,
          (before + ((xs.take (j + 1)).map Prod.snd).sum) * 100 * 10 ^ p.exponent < p.num * total
  | _, [], h, _ => absurd rfl h
  | before, [(tip, gas)], _, htotal => by
    refine ⟨0, by simp, rfl, ?_, by simp⟩
    -- The last entry brings the gas to the total, so it reaches even 100 percent.
    have h : p.num * total ≤ total * 100 * 10 ^ p.exponent := by
      rw [Nat.mul_assoc, Nat.mul_comm total]
      exact Nat.mul_le_mul_right _ hp
    simpa [htotal] using h
  | before, (tip, gas) :: b :: rest, _, htotal => by
    rw [tipAt_cons_cons]
    split
    · rename_i h
      exact ⟨0, by simp, rfl, by simpa using h, by simp⟩
    · rename_i h
      -- The first entry falls short, so count its gas before every prefix of the tail.
      have htail : total = before + gas + ((b :: rest).map Prod.snd).sum := by
        simpa [Nat.add_assoc] using htotal
      obtain ⟨i, hi, htip, hreach, hearlier⟩ := tipAt_eq_first_reaching hp (by simp) htail
      refine ⟨i + 1, Nat.succ_lt_succ hi, htip, ?_, ?_⟩
      · simpa [Nat.add_assoc] using hreach
      · intro j hj
        cases j with
        | zero => simpa using Nat.lt_of_not_ge h
        | succ j => simpa [Nat.add_assoc] using hearlier j (Nat.lt_of_succ_lt_succ hj)

/-- A regular transaction gives its effective gas price less the base fee. -/
theorem tipPerGas_of_not_frame {tx : Transaction} (h : tx.isFrame = false)
    (baseFee blobBaseFee gasUsed : Nat) :
    tipPerGas baseFee blobBaseFee tx gasUsed = effectiveGasPrice baseFee tx - baseFee := by
  cases tx <;> first | rfl | cases h

/-- If the fee check passes and gas used is within the maximum, the tip is the settled tip per gas.

EthLib divides the amount credited to the coinbase by the gas used and rounds down. -/
theorem tipPerGas_frame {tx : FrameTransaction} {maxGas gasUsed baseFee blobBaseFee : Nat}
    {fees : FrameFees} (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees)
    (hUsed : gasUsed ≤ maxGas) :
    tipPerGas baseFee blobBaseFee (.frame tx) gasUsed =
      (frameDisbursement tx fees.maxCost gasUsed baseFee blobBaseFee).priorityFee / gasUsed := by
  rw [frameDisbursement_priorityFee_maxFee h hUsed]
  rfl

namespace BlockRecord

/-- The tip at a percentile of a nonempty list is the tip of one of its entries. -/
private theorem tipAt_mem (p : Percentile) (total : Nat) :
    ∀ (before : Nat) (l : List (Nat × Nat)), l ≠ [] → tipAt p total before l ∈ l.map (·.1)
  | _, [], h => absurd rfl h
  | _, [(tip, _)], _ => by simp [tipAt]
  | before, (tip, gas) :: b :: rest, _ => by
    rw [tipAt_cons_cons]
    split
    · simp
    · exact List.mem_cons_of_mem _ (tipAt_mem p total _ (b :: rest) (by simp))

/-- A gas share that reaches a percentile also reaches any lower percentile. -/
private theorem reaches_of_lt {p q : Percentile} (hpq : p.lt q = true) {total s : Nat}
    (h : q.num * total ≤ s * 10 ^ q.exponent) : p.num * total ≤ s * 10 ^ p.exponent := by
  simp only [Percentile.lt, scaledLt_eq, decide_eq_true_eq] at hpq
  have hpos : 0 < 10 ^ q.exponent := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc p.num * total * 10 ^ q.exponent = p.num * 10 ^ q.exponent * total := by ac_rfl
    _ ≤ q.num * 10 ^ p.exponent * total := Nat.mul_le_mul_right _ (Nat.le_of_lt hpq)
    _ = q.num * total * 10 ^ p.exponent := by ac_rfl
    _ ≤ s * 10 ^ q.exponent * 10 ^ p.exponent := Nat.mul_le_mul_right _ h
    _ = s * 10 ^ p.exponent * 10 ^ q.exponent := by ac_rfl

/-- On tips sorted in ascending order, the tip at a lower percentile is not above. -/
private theorem tipAt_mono {p q : Percentile} (hpq : p.lt q = true) (total : Nat) :
    ∀ (before : Nat) (l : List (Nat × Nat)), l.Pairwise (fun a b => a.1 ≤ b.1) →
      tipAt p total before l ≤ tipAt q total before l
  | _, [], _ => Nat.le_refl _
  | _, [_], _ => Nat.le_refl _
  | before, (tip, gas) :: b :: rest, hl => by
    rw [tipAt_cons_cons, tipAt_cons_cons]
    split
    · split
      · exact Nat.le_refl _
      · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (tipAt_mem q total (before + gas) (b :: rest)
          (by simp))
        rw [← hce]
        exact (List.pairwise_cons.mp hl).1 c hc
    · split
      · rename_i h1 h2
        exact absurd (reaches_of_lt hpq h2) h1
      · exact tipAt_mono hpq total _ _ (List.pairwise_cons.mp hl).2

/-- Each reward of a nonempty block with one receipt per transaction is a transaction's tip.

Its gas comes from the receipt at the same index. -/
theorem mem_rewards {r : BlockRecord} {config : ChainConfig} {ps : List Percentile} {x : Nat}
    (hlen : r.receipts.length = r.block.transactions.length) (hne : r.block.transactions ≠ [])
    (hx : x ∈ r.rewards config ps) :
    ∃ (i : Nat) (tx : Transaction) (gas : Nat),
      r.block.transactions[i]? = some tx ∧ r.gasUsedList[i]? = some gas ∧
      x = tipPerGas r.baseFee (r.blobGasPrice config) tx gas := by
  simp only [rewards, List.mem_map] at hx
  obtain ⟨p, -, rfl⟩ := hx
  have hlenG : r.gasUsedList.length = r.block.transactions.length := by
    simp [gasUsedList, hlen]
  have hperm : (r.sortedTips config).Perm (r.tips config) := List.mergeSort_perm _ _
  have hne' : r.sortedTips config ≠ [] := by
    intro h0
    have := hperm.length_eq
    rw [h0] at this
    simp [tips, hlenG] at this
    exact hne (List.length_eq_zero_iff.mp this.symm)
  -- Undo the sort to read the transaction and its gas at the same index.
  have hm := (hperm.map (·.1)).subset (tipAt_mem p ((r.sortedTips config).map (·.2)).sum 0 _ hne')
  obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpair
  obtain ⟨tx, gas, htx, hgas, rfl⟩ := List.getElem?_zipWith_eq_some.mp hi
  exact ⟨i, tx, gas, htx, hgas, heq.symm⟩

/-- The rewards of a block without transactions are all 0. -/
theorem rewards_nil {r : BlockRecord} (h : r.block.transactions = []) (config : ChainConfig)
    (ps : List Percentile) : r.rewards config ps = ps.map fun _ => 0 := by
  simp [rewards, sortedTips, tips, h, tipAt]

/-- Along strictly increasing percentiles, the rewards of a block do not decrease. -/
theorem rewards_sorted (r : BlockRecord) (config : ChainConfig) {ps : List Percentile}
    (hps : isChain Percentile.lt ps = true) : (r.rewards config ps).Pairwise (· ≤ ·) := by
  have hs : (r.sortedTips config).Pairwise (fun a b => a.1 ≤ b.1) :=
    (List.pairwise_mergeSort (le := fun a b => decide (a.1 ≤ b.1))
      (fun _ _ _ h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simpa using Nat.le_total a.1 b.1) (r.tips config)).imp (by simp)
  refine List.pairwise_map.mpr (pairwise_of_isChain (fun _ _ hpq => ?_) (fun _ _ _ => ?_) hps)
  · exact tipAt_mono hpq _ 0 _ hs
  · exact Nat.le_trans

/-- Each reward is the tip of the first sorted transaction at which the gas reaches its share. -/
theorem getElem_rewards_eq_first_reaching {r : BlockRecord} {config : ChainConfig}
    {ps : List Percentile} {k : Nat}
    -- The position `k` is a percentile of the list.
    (hk : k < ps.length)
    -- That percentile is at most 100.
    (hp : ps[k].num ≤ 100 * 10 ^ ps[k].exponent)
    -- The block has a transaction with a receipt.
    (hne : r.sortedTips config ≠ []) :
    -- Some position `i` is a sorted transaction of the block.
    ∃ (i : Nat) (hi : i < (r.sortedTips config).length),
      -- Reward `k` is the tip of transaction `i`.
      (r.rewards config ps)[k]'(by simpa [rewards] using hk) = (r.sortedTips config)[i].1 ∧
      -- The gas up to and including `i` reaches percentile `ps[k]` of the total gas.
      ps[k].num * ((r.sortedTips config).map Prod.snd).sum ≤
        (((r.sortedTips config).take (i + 1)).map Prod.snd).sum * 100 * 10 ^ ps[k].exponent ∧
      -- The gas up to and including any earlier transaction is below that percentile of the total.
      ∀ j < i,
        (((r.sortedTips config).take (j + 1)).map Prod.snd).sum * 100 * 10 ^ ps[k].exponent <
          ps[k].num * ((r.sortedTips config).map Prod.snd).sum := by
  obtain ⟨i, hi, htip, hreach, hearlier⟩ :=
    tipAt_eq_first_reaching (before := 0) hp hne (Nat.zero_add _).symm
  exact ⟨i, hi, by simpa [rewards] using htip, by simpa using hreach,
    fun j hj => by simpa using hearlier j hj⟩

/-! ## The fee-history fork against the submission fork -/

/-- A fork that the next block reaches at a time is at most the next-block fork at that time. -/
private theorem le_forkAfter_of_mem {r : BlockRecord} {config : ChainConfig} {time : Nat}
    {f : Fork} {a : Activation} (mem : (f, a) ∈ config.activations)
    (reached : a.reached (r.block.header.number + 1) time) : f ≤ r.forkAfter config time := by
  cases active : config.activeFork (r.block.header.number + 1) time with
  | none => simp [ChainConfig.activeFork_eq_none_iff.mp active f a mem] at reached
  | some g =>
    have le := (ChainConfig.activeFork_eq_some_iff.mp active).2 f a mem reached
    unfold forkAfter
    rw [active]
    dsimp only
    split
    · exact le
    · exact Nat.le_trans le (Nat.le_of_not_le ‹_›)

/-- The next-block fork at a time is at most the next-block fork at any later time. -/
private theorem forkAfter_mono (r : BlockRecord) (config : ChainConfig) {time time' : Nat}
    (le : time ≤ time') : r.forkAfter config time ≤ r.forkAfter config time' := by
  conv => lhs; unfold forkAfter
  split
  · rename_i active
    obtain ⟨⟨a, mem, reached⟩, -⟩ := ChainConfig.activeFork_eq_some_iff.mp active
    split
    · exact le_forkAfter_of_mem mem (Activation.reached_mono (Nat.le_refl _) le reached)
    · exact ChainView.forkAfter_ge r config time'
  · exact ChainView.forkAfter_ge r config time'

/-- The fee-history fork of a block never precedes the fork of the block itself. -/
theorem fork_le_feeHistoryFork (r : BlockRecord) (config : ChainConfig) :
    r.fork ≤ r.feeHistoryFork config :=
  ChainView.forkAfter_ge r config r.block.header.timestamp.toNat

/-- The fee-history fork of a block never follows its submission fork. -/
theorem feeHistoryFork_le_submissionFork (r : BlockRecord) (config : ChainConfig) :
    r.feeHistoryFork config ≤ r.submissionFork config :=
  r.forkAfter_mono config (Nat.le_succ _)

/-- If the fee-history fork lags the submission fork, the latter activates a second later. -/
theorem submissionFork_mem_activations_of_lt (r : BlockRecord) (config : ChainConfig)
    -- The fee-history fork is strictly below the submission fork.
    (lt : r.feeHistoryFork config < r.submissionFork config) :
    -- The submission fork activates by time at exactly one second after the block.
    (r.submissionFork config, Activation.time (r.block.header.timestamp.toNat + 1)) ∈
      config.activations := by
  have below := r.fork_le_feeHistoryFork config
  unfold feeHistoryFork submissionFork at *
  generalize r.block.header.timestamp.toNat = t at *
  cases next : config.activeFork (r.block.header.number + 1) (t + 1) with
  | none =>
    simp only [forkAfter, next] at lt
    exact absurd lt (Nat.not_lt_of_le below)
  | some s =>
    -- The submission fork is the active fork, since it is above the fork of the block.
    have after : r.forkAfter config (t + 1) = s := by
      by_cases rs : r.fork ≤ s
      · simp [forkAfter, next, rs]
      · simp [forkAfter, next, rs] at lt
        exact absurd lt (Nat.not_lt_of_le below)
    rw [after] at lt ⊢
    obtain ⟨⟨a, mem, reached⟩, -⟩ := ChainConfig.activeFork_eq_some_iff.mp next
    -- Its activation is reached one second after the block, but not at the time of the block.
    have unreached : ¬ a.reached (r.block.header.number + 1) t :=
      fun now => Nat.not_lt_of_le (le_forkAfter_of_mem mem now) lt
    cases a with
    | block m => exact absurd reached (by simpa [Activation.reached] using unreached)
    | time u =>
      simp only [Activation.reached, decide_eq_true_eq] at reached unreached
      rwa [show u = t + 1 by omega] at mem

/-- The fee-history fork lags the submission fork iff a fork above it activates a second later. -/
theorem feeHistoryFork_lt_submissionFork_iff (r : BlockRecord) (config : ChainConfig) :
    -- The fee-history fork is strictly below the submission fork.
    r.feeHistoryFork config < r.submissionFork config ↔
      -- A fork above the fee-history fork activates by time exactly one second after the block.
      ∃ f, r.feeHistoryFork config < f ∧
        (f, Activation.time (r.block.header.timestamp.toNat + 1)) ∈ config.activations :=
  ⟨fun lt => ⟨r.submissionFork config, lt, r.submissionFork_mem_activations_of_lt config lt⟩,
    fun ⟨_, lt, mem⟩ =>
      Nat.lt_of_lt_of_le lt (le_forkAfter_of_mem mem (by simp [Activation.reached]))⟩

end BlockRecord

end EthLib.Execution.Rpc
