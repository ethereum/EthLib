module

public import EthLib.Execution.Rpc.Fees
public import EthLib.Execution.Proofs.Rpc.View
import EthLib.Base.Proofs.ChainConfig.Basic
import EthLib.Base.Proofs.ListChain
import EthLib.Execution.Proofs.Fees.BlobBaseFee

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
open EthLib.Execution.Transactions (effectiveGasPrice)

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
      -- Each percentile is less than the next.
      isChain Percentile.lt ps = true ∧
      -- The node holds the newest block, as `last`.
      ∃ last, v.resolve newest = .ok (some last) ∧
        -- The history is that of the range of blocks that ends at `last`, field by field.
        h = {
              -- The oldest block is the number of the first block, or the one after `last`.
              oldestBlock := ((v.feeHistoryBlocks count last).head?.map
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
                else some ((v.feeHistoryBlocks count last).map (·.rewards ps)) } := by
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

/-- Filtering a height-ordered list below `last` by a window keeps a suffix of the list. -/
private theorem suffix_filter_feeHistoryWindow (last : BlockRecord) (count : Nat) :
    ∀ xs : List BlockRecord,
      xs.Pairwise (fun a b => a.block.header.number ≤ b.block.header.number) →
      (∀ r ∈ xs, r.block.header.number ≤ last.block.header.number) →
      ∃ dropped, xs = dropped ++ xs.filter (fun r =>
        r.block.header.number ≤ last.block.header.number &&
        last.block.header.number < r.block.header.number + count)
  | [], _, _ => ⟨[], rfl⟩
  | x :: xs, ordered, upper => by
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    have upTail (r : BlockRecord) (hr : r ∈ xs) := upper r (List.mem_cons_of_mem x hr)
    by_cases hx : last.block.header.number < x.block.header.number + count
    · have all : (x :: xs).filter (fun r =>
          r.block.header.number ≤ last.block.header.number &&
          last.block.header.number < r.block.header.number + count) = x :: xs := by
        apply List.filter_eq_self.mpr
        intro r hr
        have le := upper r hr
        have large : last.block.header.number < r.block.header.number + count := by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hx
          · exact Nat.lt_of_lt_of_le hx (Nat.add_le_add_right (before r hr) _)
        simp [le, large]
      exact ⟨[], by simp [all]⟩
    · obtain ⟨dropped, eq⟩ := suffix_filter_feeHistoryWindow last count xs rest upTail
      refine ⟨x :: dropped, ?_⟩
      simp only [List.cons_append, List.filter_cons,
        show (x.block.header.number ≤ last.block.header.number &&
          last.block.header.number < x.block.header.number + count) = false by simp [hx],
        Bool.false_eq_true, ↓reduceIte]
      exact congrArg (List.cons x) eq

/-- In a valid view, canonical then pending records have strictly increasing block numbers. -/
theorem Valid.pairwise_number {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) :
    (v.canonical ++ v.pending.toList).Pairwise
      fun a b => a.block.header.number < b.block.header.number := by
  have hpos : 0 < v.canonical.length := List.length_pos_iff.mpr v.nonempty
  have headNum : v.head.block.header.number =
      v.lowest.block.header.number + (v.canonical.length - 1) := by
    rw [v.head_eq_getElem]; exact hv.number _ _
  have belowHead : ∀ a ∈ v.canonical, a.block.header.number ≤ v.head.block.header.number := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [hv.number i hi, headNum]; omega
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    rw [hv.number i hi, hv.number j hj]; omega
  · cases h : v.pending <;> simp
  · intro a ha b hb
    cases h : v.pending with
    | none => simp [h] at hb
    | some p =>
      simp [h] at hb
      have := (hv.pending p h).2.2.1
      have := belowHead a ha
      rw [hb]
      omega

/-- Shortening a fee-history block count drops a prefix of the blocks in a height-ordered view. -/
theorem feeHistoryBlocks_of_le {v : ChainView} {last : BlockRecord} {small large : Nat}
    -- The shorter request asks for at most as many blocks as the longer one.
    (le : small ≤ large)
    -- Canonical and pending records are listed in non-decreasing block-number order.
    (ordered : (v.canonical ++ v.pending.toList).Pairwise
      fun a b => a.block.header.number ≤ b.block.header.number) :
    -- The longer range is some dropped prefix followed by the shorter range.
    ∃ dropped, v.feeHistoryBlocks large last = dropped ++ v.feeHistoryBlocks small last := by
  have orderedLarge := ordered.filter (fun r =>
    r.block.header.number ≤ last.block.header.number &&
    last.block.header.number < r.block.header.number + large)
  have upper (r : BlockRecord) (hr : r ∈ v.feeHistoryBlocks large last) :
      r.block.header.number ≤ last.block.header.number := by
    have selected := (List.mem_filter.mp hr).2
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at selected
    exact selected.1
  obtain ⟨dropped, eq⟩ := suffix_filter_feeHistoryWindow last small _ orderedLarge upper
  refine ⟨dropped, eq.trans (congrArg (dropped ++ ·) ?_)⟩
  change ((v.canonical ++ v.pending.toList).filter _).filter _ = _
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases lo : last.block.header.number < r.block.header.number + small
  · have hi : last.block.header.number < r.block.header.number + large := by omega
    simp [lo, hi]
  · simp [lo]

/-- Shortening a successful fee-history request drops the same prefix from every column.

The view must list its blocks in non-decreasing number order.

The rewards stay absent with no percentile, and the oldest block moves past the dropped blocks. -/
theorem feeHistory_of_le {v : ChainView} {newest : BlockParam} {ps : List Percentile}
    -- Take the shorter and longer counts, the resolved newest block, and the longer answer.
    {small large : Nat} {last : BlockRecord} {history : FeeHistory}
    -- The shorter request asks for at most as many blocks as the longer one.
    (le : small ≤ large)
    -- The view resolves the newest block parameter to `last`.
    (resolved : v.resolve newest = .ok (some last))
    -- The longer fee-history request succeeds with `history`.
    (wide : v.feeHistory large newest ps = .ok history)
    -- Canonical and pending records are listed in non-decreasing block-number order.
    (ordered : (v.canonical ++ v.pending.toList).Pairwise
      fun a b => a.block.header.number ≤ b.block.header.number) :
    -- The shorter request succeeds, and drops one prefix `dropped` from every column.
    ∃ narrow, v.feeHistory small newest ps = .ok narrow ∧
      ∃ dropped : List BlockRecord,
        -- The longer block range is `dropped` followed by the shorter range.
        v.feeHistoryBlocks large last = dropped ++ v.feeHistoryBlocks small last ∧
        -- The base-fee column is the rows of `dropped`, then the shorter column with its forecast.
        history.baseFeePerGas = dropped.map (·.baseFee) ++ narrow.baseFeePerGas ∧
        -- The blob-base-fee column is the same rows, then the shorter column with its forecast.
        history.baseFeePerBlobGas =
          dropped.map (·.blobGasPrice v.config) ++ narrow.baseFeePerBlobGas ∧
        -- The gas-used-ratio column is the same rows, then the shorter column.
        history.gasUsedRatio =
          dropped.map (fun r => (r.block.header.gasUsed, r.block.header.gasLimit)) ++
            narrow.gasUsedRatio ∧
        -- The blob-gas-used-ratio column is the same rows, then the shorter column.
        history.blobGasUsedRatio =
          dropped.map (·.blobGasRatio v.config) ++ narrow.blobGasUsedRatio ∧
        -- The reward column is the same rows, then the shorter column, or absent in both.
        history.reward = narrow.reward.map (dropped.map (·.rewards ps) ++ ·) ∧
        -- The oldest block of the longer answer is the first of `dropped`, else the shorter one's.
        history.oldestBlock =
          (dropped.head?.map (·.block.header.number)).getD narrow.oldestBlock := by
  obtain ⟨inc, lastBlock, hr, rfl⟩ := feeHistory_eq_ok.mp wide
  rw [resolved] at hr
  cases hr
  obtain ⟨dropped, decomp⟩ := feeHistoryBlocks_of_le (last := last) le ordered
  refine ⟨_, feeHistory_eq_ok.mpr ⟨inc, last, resolved, rfl⟩, dropped, decomp, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  all_goals simp only [decomp, List.map_append, List.append_assoc]
  · by_cases hp : ps.isEmpty <;> simp [hp]
  · cases dropped <;> simp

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

/-- Cross-multiplication preserves natural-number division inequalities. -/
private theorem div_le_of_cross {a b d e : Nat} (hd : 0 < d) (he : 0 < e)
    (h : b * d ≤ a * e) : b / e ≤ a / d := by
  calc b / e = b * d / (e * d) := (Nat.mul_div_mul_right b e hd).symm
    _ ≤ a * e / (e * d) := Nat.div_le_div_right h
    _ = a / d := by rw [Nat.mul_comm e d, Nat.mul_div_mul_right a d he]

/-- Compare fake exponentials when `d ≤ e` and `b * b * d ≤ a * a * e`. -/
private theorem fakeExponential_le_of_cross {a b d e : Nat} (hd : 0 < d) (he : 0 < e)
    (hde : d ≤ e) (h₂ : b * b * d ≤ a * a * e) :
    Fees.BlobBaseFee.fakeExponential 1 b e he ≤ Fees.BlobBaseFee.fakeExponential 1 a d hd := by
  -- The linear comparison follows: directly for `b ≤ a`, and by cancelling a `b` otherwise.
  have h₁ : b * d ≤ a * e := by
    rcases Nat.le_total b a with hba | hab
    · exact Nat.le_trans (Nat.mul_le_mul_right d hba) (Nat.mul_le_mul_left a hde)
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · refine Nat.le_of_mul_le_mul_left ?_ hb
        calc b * (b * d) = b * b * d := (Nat.mul_assoc _ _ _).symm
          _ ≤ a * a * e := h₂
          _ = a * (a * e) := Nat.mul_assoc _ _ _
          _ ≤ b * (a * e) := Nat.mul_le_mul_right _ hab
  have first (x f : Nat) (hf : 0 < f) : Fees.BlobBaseFee.accum 1 x f 1 = x := by
    simp [Fees.BlobBaseFee.accum, Nat.mul_comm f x, Nat.mul_div_cancel x hf]
  -- From the quadratic term on, compare the terms without the factors `d` and `e`.
  have tail (k : Nat) :
      Fees.BlobBaseFee.accum 1 b e (k + 2) ≤ Fees.BlobBaseFee.accum 1 a d (k + 2) := by
    induction k with
    | zero =>
      simp only [Nat.zero_add, Fees.BlobBaseFee.accum, Nat.one_mul, Nat.mul_one]
      rw [Nat.mul_comm e b, Nat.mul_comm d a, Nat.mul_div_cancel b he, Nat.mul_div_cancel a hd]
      apply div_le_of_cross (Nat.mul_pos hd (by decide : 0 < 2))
        (Nat.mul_pos he (by decide : 0 < 2))
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right 2 h₂
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Fees.BlobBaseFee.accum, Fees.BlobBaseFee.accum]
      apply div_le_of_cross (Nat.mul_pos hd (by omega)) (Nat.mul_pos he (by omega))
      calc Fees.BlobBaseFee.accum 1 b e (k + 2) * b * (d * (k + 2 + 1))
          = Fees.BlobBaseFee.accum 1 b e (k + 2) * (b * d) * (k + 2 + 1) := by ac_rfl
        _ ≤ Fees.BlobBaseFee.accum 1 a d (k + 2) * (a * e) * (k + 2 + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul ih h₁)
        _ = Fees.BlobBaseFee.accum 1 a d (k + 2) * a * (e * (k + 2 + 1)) := by ac_rfl
  have term (k : Nat) :
      Fees.BlobBaseFee.accum 1 b e k * d ≤ Fees.BlobBaseFee.accum 1 a d k * e := by
    match k with
    | 0 => simp [Fees.BlobBaseFee.accum, Nat.mul_comm e d]
    | 1 => simpa only [first b e he, first a d hd] using h₁
    | k + 2 => exact Nat.mul_le_mul (tail k) hde
  have sums (k : Nat) :
      Fees.BlobBaseFee.partialSum 1 b e k * d ≤ Fees.BlobBaseFee.partialSum 1 a d k * e := by
    induction k with
    | zero => simp [Fees.BlobBaseFee.partialSum]
    | succ k ih =>
      simpa only [Fees.BlobBaseFee.partialSum, Nat.add_mul] using Nat.add_le_add ih (term k)
  let k := max (Fees.BlobBaseFee.fakeExponentialFuel 1 b e)
    (Fees.BlobBaseFee.fakeExponentialFuel 1 a d)
  have hb : Fees.BlobBaseFee.accum 1 b e k = 0 :=
    Fees.BlobBaseFee.accum_eq_zero_of_fuel_le (Nat.le_succ_of_le (Nat.le_max_left _ _))
  have ha : Fees.BlobBaseFee.accum 1 a d k = 0 :=
    Fees.BlobBaseFee.accum_eq_zero_of_fuel_le (Nat.le_succ_of_le (Nat.le_max_right _ _))
  rw [Fees.BlobBaseFee.fakeExponential_eq_partialSum hb,
    Fees.BlobBaseFee.fakeExponential_eq_partialSum ha]
  exact div_le_of_cross hd he (sums k)

/-- Compare fake exponentials when `d ≤ e`, `b / a ≤ p / q` and `(p / q)^2 ≤ e / d`. -/
private theorem fakeExponential_le_of_ratio {a b d e p q : Nat} (hd : 0 < d) (he : 0 < e)
    (hq : 0 < q) (hde : d ≤ e) (hr : b * q ≤ a * p) (h₂ : p * p * d ≤ q * q * e) :
    Fees.BlobBaseFee.fakeExponential 1 b e he ≤ Fees.BlobBaseFee.fakeExponential 1 a d hd := by
  apply fakeExponential_le_of_cross hd he hde
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hq)
  calc b * b * d * (q * q) = (b * q) * (b * q) * d := by ac_rfl
    _ ≤ (a * p) * (a * p) * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hr)
    _ = (a * a) * (p * p * d) := by ac_rfl
    _ ≤ (a * a) * (q * q * e) := Nat.mul_le_mul_left _ h₂
    _ = a * a * e * (q * q) := by ac_rfl

/-- The BPO1 blob fee at up to one Fusaka target more excess is at most the Fusaka blob fee. -/
private theorem fusaka_bpo1_fee_le {a b : Nat} (h : b ≤ a + 786432) :
    Fees.BlobBaseFee.fakeExponential 1 b 8346193 (by decide) ≤
      Fees.BlobBaseFee.fakeExponential 1 a 5007716 (by decide) := by
  by_cases hb : b ≤ 4000000
  · have floor : Fees.BlobBaseFee.fakeExponential 1 4000000 8346193 (by decide) = 1 := by
      rw [Fees.BlobBaseFee.fakeExponential_eq_partialSum (m := 20) (by decide)]
      decide
    refine Nat.le_trans (Fees.BlobBaseFee.fakeExponential_mono hb) ?_
    rw [floor, ← Fees.BlobBaseFee.fakeExponential_zero 1 (by decide : 0 < 5007716)]
    exact Fees.BlobBaseFee.fakeExponential_mono (Nat.zero_le _)
  · exact fakeExponential_le_of_ratio (p := 5) (q := 4) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by decide)

/-- The BPO2 blob fee at up to one BPO1 target more excess is at most the BPO1 blob fee. -/
private theorem bpo1_bpo2_fee_le {a b : Nat} (h : b ≤ a + 1310720) :
    Fees.BlobBaseFee.fakeExponential 1 b 11684671 (by decide) ≤
      Fees.BlobBaseFee.fakeExponential 1 a 8346193 (by decide) := by
  by_cases hb : b ≤ 8000000
  · have floor : Fees.BlobBaseFee.fakeExponential 1 8000000 11684671 (by decide) = 1 := by
      rw [Fees.BlobBaseFee.fakeExponential_eq_partialSum (m := 20) (by decide)]
      decide
    refine Nat.le_trans (Fees.BlobBaseFee.fakeExponential_mono hb) ?_
    rw [floor, ← Fees.BlobBaseFee.fakeExponential_zero 1 (by decide : 0 < 8346193)]
    exact Fees.BlobBaseFee.fakeExponential_mono (Nat.zero_le _)
  by_cases hc : b ≤ 9000000
  · have upper : Fees.BlobBaseFee.fakeExponential 1 9000000 11684671 (by decide) = 2 := by
      rw [Fees.BlobBaseFee.fakeExponential_eq_partialSum (m := 20) (by decide)]
      decide
    have lower : Fees.BlobBaseFee.fakeExponential 1 6000000 8346193 (by decide) = 2 := by
      rw [Fees.BlobBaseFee.fakeExponential_eq_partialSum (m := 20) (by decide)]
      decide
    calc Fees.BlobBaseFee.fakeExponential 1 b 11684671 (by decide)
      _ ≤ Fees.BlobBaseFee.fakeExponential 1 9000000 11684671 (by decide) :=
          Fees.BlobBaseFee.fakeExponential_mono hc
      _ = Fees.BlobBaseFee.fakeExponential 1 6000000 8346193 (by decide) :=
          upper.trans lower.symm
      _ ≤ Fees.BlobBaseFee.fakeExponential 1 a 8346193 (by decide) :=
          Fees.BlobBaseFee.fakeExponential_mono (by omega)
  · exact fakeExponential_le_of_ratio (p := 13) (q := 11) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by decide)

/-- At one excess, a larger update fraction never raises the fake exponential. -/
private theorem fakeExponential_le_of_denominator_le {n d e : Nat} (hd : 0 < d) (he : 0 < e)
    (hde : d ≤ e) :
    Fees.BlobBaseFee.fakeExponential 1 n e he ≤ Fees.BlobBaseFee.fakeExponential 1 n d hd :=
  fakeExponential_le_of_cross hd he hde (Nat.mul_le_mul_left _ hde)

/-- From Fusaka, a step to a larger target and fraction keeps the child's price under the forecast.

The forecast reads the old blob schedule, and the child the new one. -/
private theorem blobGasPrice_le_of_step {forecast actual : Fork} {old new : BlobSchedule}
    -- Both forks have the reserve price of EIP-7918.
    (hForecast : .fusaka ≤ forecast) (hActual : .fusaka ≤ actual)
    -- The new target is at least the old one.
    (hTarget : old.target.toNat ≤ new.target.toNat)
    -- The new update fraction is at least the old one.
    (hFraction : old.baseFeeUpdateFraction ≤ new.baseFeeUpdateFraction)
    -- At up to one old target more excess, the new fee is at most the old one.
    (hShift : ∀ oldExcess newExcess, newExcess ≤ oldExcess + GAS_PER_BLOB * old.target.toNat →
      Fees.BlobBaseFee.getBaseFeePerBlobGas new newExcess ≤
        Fees.BlobBaseFee.getBaseFeePerBlobGas old oldExcess)
    -- Below the reserve price, the new rule adds at most what the old rule adds.
    (hRatio : ∀ used, used * (new.max.toNat - new.target.toNat) / new.max.toNat ≤
      used * (old.max.toNat - old.target.toNat) / old.max.toNat)
    -- The excess blob gas, blob gas used and base fee per gas of the parent.
    (excess used baseFee : Nat) :
    -- The child's price is at most the forecast.
    Fees.BlobBaseFee.getBaseFeePerBlobGas new
        (Fees.BlobBaseFee.calcExcessBlobGas actual new excess used baseFee) ≤
      Fees.BlobBaseFee.getBaseFeePerBlobGas old
        (Fees.BlobBaseFee.calcExcessBlobGas forecast old excess used baseFee) := by
  have hTargetGas := Nat.mul_le_mul_left GAS_PER_BLOB hTarget
  -- At one excess, the new fee is at most the old one.
  have hFee (excess : Nat) : Fees.BlobBaseFee.getBaseFeePerBlobGas new excess ≤
      Fees.BlobBaseFee.getBaseFeePerBlobGas old excess :=
    fakeExponential_le_of_denominator_le _ _ hFraction
  rcases Nat.lt_or_ge (excess + used) (GAS_PER_BLOB * old.target.toNat) with hlt | hge
  · -- Below the old target, both excesses are 0.
    rw [Fees.BlobBaseFee.calcExcessBlobGas_of_lt _ hlt,
      Fees.BlobBaseFee.calcExcessBlobGas_of_lt _ (by omega)]
    exact hFee 0
  by_cases hBelow : Fees.BlobBaseFee.BelowReserve old excess baseFee
  · -- The new fee is lower, so the child is below the reserve price too.
    have hBelowNew : Fees.BlobBaseFee.BelowReserve new excess baseFee := by
      have := hFee excess
      rw [Fees.BlobBaseFee.belowReserve_iff] at hBelow ⊢
      omega
    rw [Fees.BlobBaseFee.calcExcessBlobGas_of_below hForecast hge hBelow]
    rcases Nat.lt_or_ge (excess + used) (GAS_PER_BLOB * new.target.toNat) with hlt | hgeNew
    · rw [Fees.BlobBaseFee.calcExcessBlobGas_of_lt _ hlt]
      exact Nat.le_trans (hFee 0) (Fees.BlobBaseFee.getBaseFeePerBlobGas_mono old (Nat.zero_le _))
    · rw [Fees.BlobBaseFee.calcExcessBlobGas_of_below hActual hgeNew hBelowNew]
      exact Nat.le_trans (Fees.BlobBaseFee.getBaseFeePerBlobGas_mono new
        (Nat.add_le_add_left (hRatio used) _)) (hFee _)
  · -- The forecast subtracts one old target, and the child adds at most the parent's blob gas.
    rw [Fees.BlobBaseFee.calcExcessBlobGas_eq_sub fun h => hBelow h.2]
    apply hShift
    have := Fees.BlobBaseFee.calcExcessBlobGas_le_add (fork := actual) (blobSchedule := new)
      excess used baseFee
    omega

/-- From Fusaka or BPO1 to a later BPO, the child blob gas price is at most the forecast price. -/
private theorem bpo_blobGasPrice_le {forecast actual : Fork}
    -- Both the forecast fork and the actual fork are from Dencun on.
    (hf : .dencun ≤ forecast) (ha : .dencun ≤ actual)
    -- The pair crosses the activation of BPO1, of BPO2, or of both.
    (hForks : (forecast = .fusaka ∧ actual = .bpo1) ∨ (forecast = .fusaka ∧ actual = .bpo2) ∨
      (forecast = .bpo1 ∧ actual = .bpo2))
    -- The excess blob gas, blob gas used and base fee per gas of the parent.
    (excess used baseFee : Nat) :
    -- The actual schedule gives a blob gas price at most the forecast price.
    Fees.BlobBaseFee.getBaseFeePerBlobGas (Fees.BlobBaseFee.blobSchedule actual ha)
        (Fees.BlobBaseFee.calcExcessBlobGas actual
          (Fees.BlobBaseFee.blobSchedule actual ha) excess used baseFee) ≤
      Fees.BlobBaseFee.getBaseFeePerBlobGas (Fees.BlobBaseFee.blobSchedule forecast hf)
        (Fees.BlobBaseFee.calcExcessBlobGas forecast
          (Fees.BlobBaseFee.blobSchedule forecast hf) excess used baseFee) := by
  -- Each comparison of schedule values is stated on its numbers, then decided.
  rcases hForks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply blobGasPrice_le_of_step (by decide) (by decide)
    · change 6 ≤ 10
      decide
    · change 5007716 ≤ 8346193
      decide
    · intro excess excess' h
      exact fusaka_bpo1_fee_le (by change _ ≤ _ + 786432 at h; exact h)
    · intro used
      change used * 5 / 15 ≤ used * 3 / 9
      omega
  · -- BPO2 at one excess costs at most BPO1, which is at most Fusaka one Fusaka target lower.
    apply blobGasPrice_le_of_step (by decide) (by decide)
    · change 6 ≤ 14
      decide
    · change 5007716 ≤ 11684671
      decide
    · intro excess excess' h
      refine Nat.le_trans (fakeExponential_le_of_denominator_le (by decide) _
        (by change 8346193 ≤ 11684671; decide)) (fusaka_bpo1_fee_le ?_)
      change _ ≤ _ + 786432 at h
      exact h
    · intro used
      change used * 7 / 21 ≤ used * 3 / 9
      omega
  · apply blobGasPrice_le_of_step (by decide) (by decide)
    · change 10 ≤ 14
      decide
    · change 8346193 ≤ 11684671
      decide
    · intro excess excess' h
      exact bpo1_bpo2_fee_le (by change _ ≤ _ + 1310720 at h; exact h)
    · intro used
      change used * 7 / 21 ≤ used * 5 / 15
      omega

/-- At the BPO1 and BPO2 activations, the parent forecast is at least the next block's blob price.

That holds on a chain that sets no blob schedule of its own, such as mainnet, Hoodi and Sepolia.

At Fusaka the next block follows the reserve price of [EIP-7918][eip-7918], unlike the forecast.

There the forecast can be below the blob gas price of the next block.

[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#specification -/
theorem Valid.blobGasPrice_le_nextBlobBaseFee_at_bpo {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- The chain sets no blob schedule of its own, so each block has that of its fork.
    (hSchedule : ∀ number time, v.config.blobScheduleAt number time = none)
    -- The canonical block at `i` is not the head.
    {i : Nat} (hi : i + 1 < v.canonical.length)
    -- The parent forecast is at Fusaka or BPO1, and the next block at a later BPO.
    (hForks : (v.canonical[i].feeHistoryFork v.config = .fusaka ∧
        v.canonical[i + 1].fork = .bpo1) ∨
      (v.canonical[i].feeHistoryFork v.config = .fusaka ∧
        v.canonical[i + 1].fork = .bpo2) ∨
      (v.canonical[i].feeHistoryFork v.config = .bpo1 ∧
        v.canonical[i + 1].fork = .bpo2)) :
    -- The blob gas price of the next canonical block is at most the forecast of the parent.
    v.canonical[i + 1].blobGasPrice v.config ≤ v.canonical[i].nextBlobBaseFee v.config := by
  have hForecast : .dencun ≤ v.canonical[i].feeHistoryFork v.config := by
    rcases hForks with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have hActual : .dencun ≤ v.canonical[i + 1].fork := by
    rcases hForks with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
  have schedules (fork : Fork) (number time : Nat) :
      Fees.BlobBaseFee.chainBlobSchedule v.config fork number time =
        Fees.BlobBaseFee.blobSchedule fork :=
    Fees.BlobBaseFee.chainBlobSchedule_of_none (hSchedule number time)
  obtain ⟨hst, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  obtain ⟨parent, hlast, _, hch⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  rw [chainAt_getLast] at hlast
  cases hlast
  have hcheck := checkHeaderWithoutSeal_eq_ok_iff.mp hch
  have hParis : .paris ≤ v.canonical[i + 1].fork := Nat.le_trans (by decide) hActual
  have hLondon : .london ≤ v.canonical[i].fork := hcheck.1 hParis
  have hExcess := hcheck.2.2.1 hActual hLondon
  change (v.canonical[i + 1].block.header.excessBlobGas hActual).toNat =
    expectedExcessBlobGas hLondon hActual v.canonical[i].block.header
      (Fees.BlobBaseFee.chainBlobSchedule v.config v.canonical[i + 1].fork
        v.canonical[i + 1].block.header.number v.canonical[i + 1].block.header.timestamp.toNat)
    at hExcess
  unfold BlockRecord.nextBlobBaseFee BlockRecord.blobGasPrice
  simp only [hForecast, hActual, hLondon, ↓reduceDIte, Transactions.blobGasPriceOf,
    Evm.BlockEnvironment.blobBaseFee, blockEnvironment]
  rw [hExcess]
  simp only [Option.getD, expectedExcessBlobGas, schedules]
  exact bpo_blobGasPrice_le hForecast hActual hForks _ _ _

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

namespace Percentile

/-- At a fixed spacing, increasing the numerator cannot lower the rounded integer. -/
private theorem roundEven_mono {n m : Nat} (h : n ≤ m) (d : Nat) :
    roundEven n d ≤ roundEven m d := by
  have hq := Nat.div_le_div_right (c := d) h
  simp only [roundEven]
  -- Only a shared integer part needs a comparison with the midpoint.
  by_cases he : n / d = m / d
  · rw [he]
    split <;> split <;> omega
  · split <;> split <;> omega

/-- Scaling both terms of a ratio by the same positive factor preserves its rounding. -/
private theorem roundBinary_mul (n d : Nat) {k : Nat} (hk : 0 < k) :
    roundBinary (n * k) (d * k) = roundBinary n d := by
  simp only [roundBinary]
  rw [Nat.mul_div_mul_right _ _ hk, Nat.mul_right_comm d k]
  simp only [roundEven, Nat.mul_div_mul_right _ _ hk, ← Nat.mul_assoc,
    Nat.mul_lt_mul_right hk, Nat.mul_right_cancel_iff hk]

/-- Rounding to binary64 precision preserves order even across a change of spacing. -/
private theorem roundBinary_mono {n m : Nat} (h : n ≤ m) (d : Nat) :
    roundBinary n d ≤ roundBinary m d := by
  let i := (n / d).log2 - 52
  let j := (m / d).log2 - 52
  have hij : i ≤ j := by
    have hdiv := Nat.div_le_div_right (c := d) h
    by_cases hz : n / d = 0
    · simp [i, hz]
    have hm := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hz) hdiv)
    exact Nat.sub_le_sub_right ((Nat.le_log2 hm).mpr
      (Nat.le_trans (Nat.log2_self_le hz) hdiv)) _
  change roundEven n (d * 2 ^ i) * 2 ^ i ≤ roundEven m (d * 2 ^ j) * 2 ^ j
  rcases Nat.eq_or_lt_of_le hij with he | hlt
  · rw [he]
    exact Nat.mul_le_mul_right _ (roundEven_mono h _)
  -- The lower interval rounds at most to its upper endpoint.
  have hlow : n / (d * 2 ^ i) < 2 ^ 53 := by
    rw [← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),
      ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide)
      (by unfold i; omega))
  -- The higher interval rounds at least to its lower endpoint.
  have hhigh : 2 ^ 52 ≤ m / (d * 2 ^ j) := by
    have hz : m / d ≠ 0 := by
      intro hz
      simp [j, hz] at hlt
    rw [← Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),
      ← Nat.pow_add, Nat.add_sub_of_le (show 52 ≤ (m / d).log2 by unfold j at hlt; omega)]
    exact Nat.log2_self_le hz
  calc
    _ ≤ 2 ^ 53 * 2 ^ i := Nat.mul_le_mul_right _ (by simp only [roundEven]; split <;> omega)
    _ ≤ 2 ^ 52 * 2 ^ j := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [roundEven]; split <;> omega)

/-- The shortcut for a huge decimal exponent gives the same rounded percentile. -/
private theorem binaryUnits_eq (p : Percentile) :
    p.binaryUnits = roundBinary (p.num * units) (10 ^ p.exponent) := by
  simp only [binaryUnits]
  split
  · rename_i h
    have hlt := lt_ten_pow_of_log2_lt h
    have hz := Nat.div_eq_of_lt (show p.num * units < 10 ^ p.exponent by omega)
    simp [roundBinary, roundEven, hz, hlt]
  · rfl

/-- Decimal percentiles in increasing order give nondecreasing integer gas thresholds. -/
theorem gasThreshold_mono {p q : Percentile} (hpq : p.lt q = true) (total : Nat) :
    p.gasThreshold total ≤ q.gasThreshold total := by
  simp only [Percentile.lt, scaledLt_eq, decide_eq_true_eq] at hpq
  apply Nat.div_le_div_right
  apply roundBinary_mono
  apply roundBinary_mono
  apply Nat.mul_le_mul_left
  -- Compare the two decimal inputs over a common denominator before their first rounding.
  rw [binaryUnits_eq, binaryUnits_eq,
    ← roundBinary_mul _ _ (Nat.pow_pos (by decide : 0 < 10) (n := q.exponent)),
    ← roundBinary_mul (q.num * units) _ (Nat.pow_pos (by decide : 0 < 10) (n := p.exponent)),
    Nat.mul_comm (10 ^ q.exponent) (10 ^ p.exponent)]
  apply roundBinary_mono
  rw [Nat.mul_right_comm p.num, Nat.mul_right_comm q.num]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt hpq)

/-- A value with at most 53 significant bits, times a power of two, rounds to itself. -/
private theorem roundBinary_mul_pow {k : Nat} (hk : k < 2 ^ 53) (t : Nat) {d : Nat} (hd : 0 < d) :
    roundBinary (k * 2 ^ t * d) d = k * 2 ^ t := by
  -- The spacing divides the value, since its exponent is at most t.
  have hdvd : 2 ^ ((k * 2 ^ t).log2 - 52) ∣ k * 2 ^ t := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    have hne : k * 2 ^ t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hpos (Nat.pow_pos (by decide)))
    have hlog : (k * 2 ^ t).log2 < 53 + t := (Nat.log2_lt hne).mpr (by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos (by decide)))
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) k
  have hs : 0 < 2 ^ ((k * 2 ^ t).log2 - 52) := Nat.pow_pos (by decide)
  simp only [roundBinary, Nat.mul_div_cancel _ hd]
  generalize 2 ^ ((k * 2 ^ t).log2 - 52) = s at hdvd hs ⊢
  obtain ⟨c, hc⟩ := hdvd
  have hcd : k * 2 ^ t * d = c * (d * s) := by rw [hc]; ac_rfl
  have hpos : 0 < d * s := Nat.mul_pos hd hs
  -- The quotient is exactly c, strictly below the midpoint with c + 1.
  have hmid : 2 * (c * (d * s)) < (2 * c + 1) * (d * s) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  simp only [roundEven, hcd, Nat.mul_div_cancel _ hpos, hmid, true_or, ↓reduceIte]
  rw [hc, Nat.mul_comm]

/-- For a percentile up to 100 and a total below 2^53 / 100, the threshold is at most the total. -/
theorem gasThreshold_le_self {p : Percentile} {total : Nat}
    -- The percentile is at most 100, as the reader of the request checks.
    (hp : p.num ≤ 100 * 10 ^ p.exponent)
    -- The total times 100 is below 2^53, so binary64 holds it exactly.
    (htotal : total * 100 < 2 ^ 53) :
    p.gasThreshold total ≤ total := by
  have hunits : units = 2 ^ (1022 + 52) := units.eq_1
  have hten : 0 < 10 ^ p.exponent := Nat.pow_pos (by decide)
  -- The percentile rounds to at most 100, which binary64 holds exactly.
  have hbin : p.binaryUnits ≤ 100 * units := by
    have h := roundBinary_mul_pow (k := 100) (by decide) (1022 + 52) hten
    rw [← hunits] at h
    rw [binaryUnits_eq, ← h]
    apply roundBinary_mono
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by simpa [Nat.mul_comm] using hp)
  -- The total is exact in binary64.
  have hgas : roundBinary total 1 = total := by
    simpa using roundBinary_mul_pow (k := total) (by omega) 0 Nat.one_pos
  simp only [gasThreshold, hgas]
  -- The product is at most total * 100, also exact.
  have hprod : roundBinary (total * p.binaryUnits) 1 ≤ total * 100 * units := by
    have h := roundBinary_mul_pow htotal (1022 + 52) Nat.one_pos
    rw [Nat.mul_one, ← hunits] at h
    rw [← h]
    apply roundBinary_mono
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hbin
  -- The quotient by 100 is at most the total, exact again.
  have hquot : roundBinary (roundBinary (total * p.binaryUnits) 1) 100 ≤ total * units := by
    have h := roundBinary_mul_pow (k := total) (by omega) (1022 + 52) (d := 100) (by decide)
    rw [← hunits] at h
    rw [← h]
    apply roundBinary_mono
    rw [Nat.mul_right_comm]
    exact hprod
  have hpos : 0 < units := by
    have h := Nat.two_pow_pos (1022 + 52)
    rwa [← hunits] at h
  calc _ ≤ total * units / units := Nat.div_le_div_right hquot
    _ = total := Nat.mul_div_cancel _ hpos

end Percentile

/-- For two or more entries, select the first tip or count its gas before the tail. -/
private theorem tipAt_cons_cons (p : Percentile) (total before tip gas : Nat) (b : Nat × Nat)
    (rest : List (Nat × Nat)) :
    tipAt p total before ((tip, gas) :: b :: rest) =
      if p.gasThreshold total ≤ before + gas then tip
      else tipAt p total (before + gas) (b :: rest) := by
  simp only [tipAt, tipAt.go]

/-- The selected tip ends the first nonempty prefix to reach the integer gas threshold. -/
theorem tipAt_eq_first_reaching {p : Percentile} {total : Nat}
    -- The threshold is at most the total, as when p ≤ 100 and 100 times the total is below 2^53.
    (hp : p.gasThreshold total ≤ total) :
    -- Take any nonempty list, with the gas before it included in the total.
    ∀ {before : Nat} {xs : List (Nat × Nat)}, xs ≠ [] → total = before + (xs.map Prod.snd).sum →
      -- The selected tip comes from position i.
      ∃ (i : Nat) (hi : i < xs.length), tipAt p total before xs = xs[i].1 ∧
        -- Gas through i reaches the threshold.
        p.gasThreshold total ≤ before + ((xs.take (i + 1)).map Prod.snd).sum ∧
        -- Every earlier prefix falls short.
        ∀ j < i, before + ((xs.take (j + 1)).map Prod.snd).sum < p.gasThreshold total
  | _, [], h, _ => absurd rfl h
  | before, [(tip, gas)], _, htotal => by
    refine ⟨0, by simp, rfl, ?_, by simp⟩
    simpa [htotal] using hp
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

namespace BlockRecord

/-- The tip at a percentile of a nonempty list is the tip of one of its entries. -/
private theorem tipAt_mem (p : Percentile) (total : Nat) :
    ∀ (before : Nat) (l : List (Nat × Nat)), l ≠ [] → tipAt p total before l ∈ l.map (·.1)
  | _, [], h => absurd rfl h
  | _, [(tip, _)], _ => by simp [tipAt, tipAt.go]
  | before, (tip, gas) :: b :: rest, _ => by
    rw [tipAt_cons_cons]
    split
    · simp
    · exact List.mem_cons_of_mem _ (tipAt_mem p total _ (b :: rest) (by simp))

/-- On tips sorted in ascending order, the tip at a lower percentile is not above. -/
private theorem tipAt_mono {p q : Percentile} (hpq : p.lt q = true) (total : Nat) :
    ∀ (before : Nat) (l : List (Nat × Nat)), l.Pairwise (fun a b => a.1 ≤ b.1) →
      tipAt p total before l ≤ tipAt q total before l
  | _, [], _ => by simp [tipAt, tipAt.go]
  | _, [(_, _)], _ => by simp [tipAt, tipAt.go]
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
        exact absurd (Nat.le_trans (Percentile.gasThreshold_mono hpq total) h2) h1
      · exact tipAt_mono hpq total _ _ (List.pairwise_cons.mp hl).2

/-- Each reward of a block with transactions, and as many receipts, is a tip.

It is the price per gas that one of its transactions pays, minus the base fee of the block. -/
theorem mem_rewards {r : BlockRecord} {ps : List Percentile} {x : Nat}
    (hlen : r.receipts.length = r.block.transactions.length) (hne : r.block.transactions ≠ [])
    (hx : x ∈ r.rewards ps) :
    ∃ tx ∈ r.block.transactions, x = effectiveGasPrice r.baseFee tx - r.baseFee := by
  simp only [rewards, List.mem_map] at hx
  obtain ⟨p, -, rfl⟩ := hx
  have hlenG : r.gasUsedList.length = r.block.transactions.length := by
    simp [gasUsedList, hlen]
  have htips : r.tips.map (·.1) =
      r.block.transactions.map fun tx => effectiveGasPrice r.baseFee tx - r.baseFee := by
    simp [tips, List.map_fst_zip, hlenG]
  have hperm : r.sortedTips.Perm r.tips := List.mergeSort_perm _ _
  have hne' : r.sortedTips ≠ [] := by
    intro h0
    have := hperm.length_eq
    rw [h0] at this
    simp [tips, hlenG] at this
    exact hne (List.length_eq_zero_iff.mp this.symm)
  have hm := (hperm.map (·.1)).subset (tipAt_mem p (r.sortedTips.map (·.2)).sum 0 _ hne')
  rw [htips, List.mem_map] at hm
  obtain ⟨tx, htx, heq⟩ := hm
  exact ⟨tx, htx, heq.symm⟩

/-- The rewards of a block without transactions are all 0. -/
theorem rewards_nil {r : BlockRecord} (h : r.block.transactions = []) (ps : List Percentile) :
    r.rewards ps = ps.map fun _ => 0 := by
  simp [rewards, sortedTips, tips, h, tipAt, tipAt.go]

/-- The tips in the sorted pairs do not decrease. -/
private theorem sortedTips_pairwise (r : BlockRecord) :
    r.sortedTips.Pairwise (fun a b => a.1 ≤ b.1) :=
    (List.pairwise_mergeSort (le := fun a b => decide (a.1 ≤ b.1))
      (fun _ _ _ h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simpa using Nat.le_total a.1 b.1) r.tips).imp (by simp)

/-- Along strictly increasing percentiles, the rewards of a block do not decrease. -/
theorem rewards_sorted (r : BlockRecord) {ps : List Percentile}
    (hps : isChain Percentile.lt ps = true) : (r.rewards ps).Pairwise (· ≤ ·) := by
  have hs := sortedTips_pairwise r
  refine List.pairwise_map.mpr (pairwise_of_isChain (fun _ _ hpq => ?_) (fun _ _ _ => ?_) hps)
  · exact tipAt_mono hpq _ 0 _ hs
  · exact Nat.le_trans

/-- Each reward is the first sorted tip whose cumulative gas reaches the integer threshold. -/
theorem getElem_rewards_eq_first_reaching {r : BlockRecord} {ps : List Percentile} {k : Nat}
    -- The position `k` is a percentile of the list.
    (hk : k < ps.length)
    -- The gas from the receipts covers the rounded threshold.
    (hp : ps[k].gasThreshold (r.sortedTips.map Prod.snd).sum ≤ (r.sortedTips.map Prod.snd).sum)
    -- The block has a transaction with a receipt.
    (hne : r.sortedTips ≠ []) :
    -- Some position `i` is a sorted transaction of the block.
    ∃ (i : Nat) (hi : i < r.sortedTips.length),
      -- Reward `k` is the tip of transaction `i`.
      (r.rewards ps)[k]'(by simpa [rewards] using hk) = r.sortedTips[i].1 ∧
      -- The gas through `i` reaches the threshold.
      ps[k].gasThreshold (r.sortedTips.map Prod.snd).sum ≤
        ((r.sortedTips.take (i + 1)).map Prod.snd).sum ∧
      -- The gas through any earlier transaction falls short.
      ∀ j < i, ((r.sortedTips.take (j + 1)).map Prod.snd).sum <
        ps[k].gasThreshold (r.sortedTips.map Prod.snd).sum := by
  obtain ⟨i, hi, htip, hreach, hearlier⟩ :=
    tipAt_eq_first_reaching (before := 0) hp hne (Nat.zero_add _).symm
  exact ⟨i, hi, by simpa [rewards] using htip, by simpa using hreach,
    fun j hj => by simpa using hearlier j hj⟩

/-- On sorted tips, the walk is at most the bound iff all fit or the fitting ones suffice. -/
private theorem tipAt_le_iff (p : Percentile) (total bound : Nat) :
    -- The walk starts with the gas of the preceding entries.
    ∀ (before : Nat) (xs : List (Nat × Nat)),
      -- The tips do not decrease.
      xs.Pairwise (fun a b => a.1 ≤ b.1) →
      -- Keep the entries at or below the bound.
      let low := xs.filter fun x => decide (x.1 ≤ bound)
      -- Every entry fits, or some fit and their gas, plus the gas before, reaches the threshold.
      tipAt p total before xs ≤ bound ↔
        (∀ x ∈ xs, x.1 ≤ bound) ∨
          (low ≠ [] ∧ p.gasThreshold total ≤ before + (low.map Prod.snd).sum)
  | _, [], _ => by simp [tipAt, tipAt.go]
  | _, [(tip, gas)], _ => by
    by_cases fits : tip ≤ bound <;> simp [tipAt, tipAt.go, fits]
  | before, (tip, gas) :: b :: rest, sorted => by
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    by_cases fits : tip ≤ bound
    · rw [tipAt_cons_cons]
      dsimp only
      rw [List.filter_cons_of_pos (by simpa using fits)]
      simp only [fits, List.map_cons, List.sum_cons, ne_eq, List.cons_ne_nil,
        not_false_eq_true, true_and, List.forall_mem_cons, ← Nat.add_assoc]
      split
      · rename_i enough
        exact iff_of_true fits (.inr (Nat.le_trans enough (Nat.le_add_right _ _)))
      · rename_i short
        have ih := tipAt_le_iff p total bound (before + gas) (b :: rest) tail
        dsimp only at ih
        rw [ih]
        -- An empty remainder below the bound adds no gas to a sum that fell short.
        cases (b :: rest).filter (fun x => decide (x.1 ≤ bound)) with
        | nil => simp [short]
        | cons => simp
    · -- Once the first tip is too high, no later entry can bring the reward down.
      have high : ∀ x ∈ (tip, gas) :: b :: rest, ¬ x.1 ≤ bound := by
        intro x mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact fits
        · exact fun le => fits (Nat.le_trans (first x later) le)
      have none : (((tip, gas) :: b :: rest).filter fun x => decide (x.1 ≤ bound)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x mem h => high x mem (of_decide_eq_true h))
      obtain ⟨x, mem, eq⟩ := List.mem_map.mp
        (tipAt_mem p total before ((tip, gas) :: b :: rest) (by simp))
      dsimp only
      rw [none, ← eq]
      simp [high x mem, fits]

/-- Whether a reward is at most a bound follows from the tips in transaction order, unsorted. -/
theorem getElem_rewards_le_iff {r : BlockRecord} {ps : List Percentile} {k : Nat}
    -- The request includes the percentile at position `k`.
    (hk : k < ps.length) (bound : Nat) :
    -- Keep the pairs of tip and gas, in transaction order, whose tip is at most the bound.
    let low := r.tips.filter fun x => decide (x.1 ≤ bound)
    -- The reward is at most the bound exactly in these two cases.
    (r.rewards ps)[k]'(by simpa [rewards] using hk) ≤ bound ↔
      -- Every tip fits; this covers no tips and a rounded threshold above the total.
      (∀ x ∈ r.tips, x.1 ≤ bound) ∨
      -- At least one tip fits and the gas of all such entries reaches the threshold.
      (low ≠ [] ∧ ps[k].gasThreshold (r.tips.map Prod.snd).sum ≤ (low.map Prod.snd).sum) := by
  have perm : r.sortedTips.Perm r.tips := List.mergeSort_perm _ _
  have ordered := sortedTips_pairwise r
  have kept := perm.filter (fun x => decide (x.1 ≤ bound))
  have selected := tipAt_le_iff ps[k] (r.sortedTips.map Prod.snd).sum bound 0
    r.sortedTips ordered
  dsimp only at selected
  simp only [rewards, List.getElem_map, selected]
  -- Sorting preserves both gas sums and the presence of a tip at or below the bound.
  simp only [Nat.zero_add, perm.mem_iff, (perm.map Prod.snd).sum_nat,
    (kept.map Prod.snd).sum_nat, ne_eq, ← List.length_eq_zero_iff, kept.length_eq]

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


/-- State of a single forward pass that computes a fee-history reward row across sorted tips. -/
structure RewardCursor where
  /-- Percentiles still awaiting a reward value. -/
  percentiles : List Percentile
  /-- Remaining sorted `(tip, gas)` pairs of the block. -/
  tips : List (Nat × Nat)
  /-- Cumulative gas counted before the head of `tips`. -/
  usedGas : Nat
  /-- Collected rewards in reverse order. -/
  collected : List Nat

/-- One step of the forward reward pass: either advance to the next tip or record one percentile. -/
def RewardCursor.step (total : Nat) (cursor : RewardCursor) : RewardCursor :=
  match cursor.percentiles with
  | [] => cursor
  | p :: rest =>
    match cursor.tips with
    | [] =>
      { percentiles := rest, tips := [], usedGas := cursor.usedGas,
        collected := 0 :: cursor.collected }
    | [(tip, gas)] =>
      { percentiles := rest, tips := [(tip, gas)], usedGas := cursor.usedGas,
        collected := tip :: cursor.collected }
    | (tip, gas) :: next :: more =>
      if p.gasThreshold total ≤ cursor.usedGas + gas then
        { percentiles := rest, tips := (tip, gas) :: next :: more, usedGas := cursor.usedGas,
          collected := tip :: cursor.collected }
      else
        { percentiles := p :: rest, tips := next :: more, usedGas := cursor.usedGas + gas,
          collected := cursor.collected }

/-- Compute a block's fee-history reward row in one forward pass over its sorted tips. -/
def BlockRecord.rewardsForward (r : BlockRecord) (ps : List Percentile) : List Nat :=
  let sorted := r.sortedTips
  let total := (sorted.map Prod.snd).sum
  let start : RewardCursor :=
    { percentiles := ps, tips := sorted, usedGas := 0, collected := [] }
  (Nat.repeat (RewardCursor.step total) (ps.length + sorted.length) start).collected.reverse

/-- If the first percentile misses a tip, later increasing percentiles miss it too. -/
private theorem map_tipAt_skip (p : Percentile) (ps : List Percentile) (total used tip gas : Nat)
    (next : Nat × Nat) (more : List (Nat × Nat))
    (inc : isChain Percentile.lt (p :: ps) = true)
    (miss : ¬ p.gasThreshold total ≤ used + gas) :
    (p :: ps).map (fun q => tipAt q total used ((tip, gas) :: next :: more)) =
      (p :: ps).map (fun q => tipAt q total (used + gas) (next :: more)) := by
  induction ps generalizing p with
  | nil => simp [tipAt, tipAt.go, miss]
  | cons q rest ih =>
    have hc := isChain_eq_true.mp inc
    cases hc with
    | cons_cons hpq hrest =>
      have qmiss : ¬ q.gasThreshold total ≤ used + gas :=
        fun h => miss (Nat.le_trans (Percentile.gasThreshold_mono hpq total) h)
      rw [List.map_cons, ih q (isChain_eq_true.mpr hrest) qmiss]
      simp [tipAt, tipAt.go, miss]

/-- Repeating a step starts by applying the step once, then repeating on the result. -/
private theorem repeat_succ_left {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih => change f (Nat.repeat f (k + 1) x) = f (Nat.repeat f k (f x)); rw [ih]

/-- Enough steps of the forward cursor match `tipAt` on every remaining percentile. -/
private theorem repeat_step_collected (total steps : Nat) (cursor : RewardCursor)
    (enough : cursor.percentiles.length + cursor.tips.length ≤ steps)
    (inc : isChain Percentile.lt cursor.percentiles = true) :
    (Nat.repeat (RewardCursor.step total) steps cursor).collected.reverse =
      cursor.collected.reverse ++
        cursor.percentiles.map (fun q => tipAt q total cursor.usedGas cursor.tips) := by
  induction steps generalizing cursor with
  | zero =>
    have hp : cursor.percentiles = [] := List.length_eq_zero_iff.mp (by omega)
    simp [Nat.repeat, hp]
  | succ k ih =>
    cases hps : cursor.percentiles with
    | nil =>
      have idle : ∀ n, Nat.repeat (RewardCursor.step total) n cursor = cursor := by
        intro n
        induction n with
        | zero => rfl
        | succ m ihm =>
          simp only [Nat.repeat, ihm]
          simp [RewardCursor.step, hps]
      simp [idle]
    | cons p rest =>
      have incRest : isChain Percentile.lt rest = true := by
        rw [hps] at inc
        have hc := isChain_eq_true.mp inc
        cases hc with
        | singleton => exact isChain_eq_true.mpr .nil
        | cons_cons _ hrest => exact isChain_eq_true.mpr hrest
      rw [repeat_succ_left]
      cases htips : cursor.tips with
      | nil =>
        have hstep : RewardCursor.step total cursor =
            { percentiles := rest, tips := [], usedGas := cursor.usedGas,
              collected := 0 :: cursor.collected } := by
          simp [RewardCursor.step, hps, htips]
        rw [hstep, ih _ (by simp [hps, htips] at enough ⊢; omega) incRest]
        simp [tipAt, tipAt.go]
      | cons head tail =>
        obtain ⟨tip, gas⟩ := head
        cases tail with
        | nil =>
          have hstep : RewardCursor.step total cursor =
              { percentiles := rest, tips := [(tip, gas)], usedGas := cursor.usedGas,
                collected := tip :: cursor.collected } := by
            simp [RewardCursor.step, hps, htips]
          rw [hstep, ih _ (by simp [hps, htips] at enough ⊢; omega) incRest]
          simp [tipAt, tipAt.go]
        | cons next more =>
          by_cases hit : p.gasThreshold total ≤ cursor.usedGas + gas
          · have hstep : RewardCursor.step total cursor =
                { percentiles := rest, tips := (tip, gas) :: next :: more,
                  usedGas := cursor.usedGas, collected := tip :: cursor.collected } := by
              simp [RewardCursor.step, hps, htips, hit]
            rw [hstep, ih _ (by simp [hps, htips] at enough ⊢; omega) incRest]
            simp [tipAt, tipAt.go, hit]
          · have hstep : RewardCursor.step total cursor =
                { percentiles := p :: rest, tips := next :: more,
                  usedGas := cursor.usedGas + gas, collected := cursor.collected } := by
              simp [RewardCursor.step, hps, htips, hit]
            rw [hstep, ih _ (by simp [hps, htips] at enough ⊢; omega) (hps ▸ inc)]
            rw [map_tipAt_skip p rest total cursor.usedGas tip gas next more (hps ▸ inc) hit]

/-- Along strictly increasing percentiles, one forward scan computes the reward row of a block. -/
theorem BlockRecord.rewardsForward_eq_rewards (r : BlockRecord) {ps : List Percentile}
    -- The percentiles strictly increase.
    (hps : isChain Percentile.lt ps = true) :
    -- The single forward pass produces the same reward list as evaluating each percentile alone.
    r.rewardsForward ps = r.rewards ps := by
  simpa [BlockRecord.rewardsForward, BlockRecord.rewards] using
    repeat_step_collected (r.sortedTips.map Prod.snd).sum (ps.length + r.sortedTips.length)
      { percentiles := ps, tips := r.sortedTips, usedGas := 0, collected := [] }
      (Nat.le_refl _) hps

end EthLib.Execution.Rpc
