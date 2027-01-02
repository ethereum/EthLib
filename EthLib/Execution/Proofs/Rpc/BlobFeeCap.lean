module

public import EthLib.Execution.Proofs.Rpc.Fees
import EthLib.Execution.Proofs.Blocks.BlobBaseFeeChain
import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
import EthLib.Execution.Proofs.Fees.BlobBaseFeeGrowth

/-!
# Proofs: how long a blob fee cap from the fee history lasts

A one-block [fee history] at the head gives the blob base fee of the head first.

From Pectra, twice the blob price of a block covers the next 5 blocks, plus one wei the next 8.

At Dencun, the same holds for 3 and 5 blocks, on a chain with the blob schedules of its forks.

The block must follow the lowest block of the view, as the head does in a later view.

[fee history]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/fee_market.yaml
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Fees.BlobBaseFee

-- A chain that sets no blob schedule of its own gives each block the schedule of its fork.
private theorem chainBlobSchedule_of_forks {config : ChainConfig}
    (hSchedule : ∀ number time, config.blobScheduleAt number time = none)
    {fork : Fork} {number time : Nat} :
    chainBlobSchedule config fork number time = blobSchedule fork :=
  chainBlobSchedule_of_none (hSchedule number time)

/-- Without a chain blob schedule, a record's blob price is its fork's fee at its excess. -/
private theorem BlockRecord.blobGasPrice_of_forks {r : BlockRecord} {config : ChainConfig}
    (hSchedule : ∀ number time, config.blobScheduleAt number time = none)
    (h : .dencun ≤ r.fork) :
    r.blobGasPrice config = getBaseFeePerBlobGas (blobSchedule r.fork h)
      (r.block.header.excessBlobGas h).toNat := by
  simp [BlockRecord.blobGasPrice, Transactions.blobGasPriceOf, Evm.BlockEnvironment.blobBaseFee,
    blockEnvironment, h, chainBlobSchedule_of_forks hSchedule]

namespace ChainView

-- Both the maximum and the gap between maximum and target of the fork schedules never fall.
private theorem blobSchedule_mono {a b : Fork} (h : .dencun ≤ a) (le : a ≤ b) :
    let first := blobSchedule a h
    let last := blobSchedule b (Nat.le_trans h le)
    first.max.toNat ≤ last.max.toNat ∧
      first.max.toNat - first.target.toNat ≤ last.max.toNat - last.target.toNat := by
  unfold blobSchedule
  repeat' split
  all_goals first | decide | exact absurd (Nat.le_trans ‹_› le) ‹_›

variable {v : ChainView} {checkSeal : Bool}

-- Each canonical block after the lowest passes the header check against the block before it.
private theorem Valid.checkHeaderWithoutSeal_succ (hv : v.Valid checkSeal)
    (hSchedule : ∀ number time, v.config.blobScheduleAt number time = none)
    {j : Nat} (hj : j + 1 < v.canonical.length) :
    ∃ le : v.canonical[j].fork ≤ v.canonical[j + 1].fork,
      checkHeaderWithoutSeal le v.canonical[j].block.header v.canonical[j + 1].block.header
        (blobSchedule v.canonical[j + 1].fork) = .ok () := by
  obtain ⟨run, -⟩ := stateTransition_steps (hv.follows j hj).1
  obtain ⟨parent, found, le, checked⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  rw [chainAt_getLast, Option.some.injEq] at found
  subst parent
  simp only [BlockRecord.recent, chainAt, chainBlobSchedule_of_forks hSchedule] at le checked
  exact ⟨le, checked⟩

-- Each canonical block after the lowest passes its transition on a chain with the view's config.
private theorem Valid.stateTransition_of_pos (hv : v.Valid checkSeal) {j : Nat} (hj : 0 < j)
    (inside : j < v.canonical.length) :
    ∃ chain post, chain.config = v.config ∧
      stateTransition chain v.canonical[j].block checkSeal = .ok post := by
  cases j with
  | zero => exact absurd hj (Nat.lt_irrefl 0)
  | succ j => exact ⟨_, _, rfl, (hv.follows j inside).1⟩

/-- A window starting after the lowest block adds at most the last schedule's bound per step.

The lowest block is an input, so its blob gas need not meet its fork's limit. -/
private theorem Valid.excessBlobGas_le_add_rise
    -- A valid chain view.
    (hv : v.Valid checkSeal)
    -- Its chain sets no blob schedule of its own.
    (hSchedule : ∀ number time, v.config.blobScheduleAt number time = none)
    -- The window starts after the lowest block and ends within the canonical chain.
    {i k : Nat} (hi : 0 < i) (hk : i + k < v.canonical.length)
    -- The first block has an excess blob gas field.
    (h : .dencun ≤ v.canonical[i].fork) :
    -- The last block is at the same fork or a later one.
    ∃ le : v.canonical[i].fork ≤ v.canonical[i + k].fork,
      let last := Nat.le_trans h le
      let s := blobSchedule v.canonical[i + k].fork last
      -- Its schedule bounds the rise in excess blob gas over all k steps.
      (v.canonical[i + k].block.header.excessBlobGas last).toNat ≤
        (v.canonical[i].block.header.excessBlobGas h).toNat +
          k * (GAS_PER_BLOB * (s.max.toNat - s.target.toNat)) := by
  induction k with
  | zero => exact ⟨Nat.le_refl _, by simp⟩
  | succ k ih =>
    obtain ⟨prev, bound⟩ := ih (by omega) h
    have hd : .dencun ≤ v.canonical[i + k].fork := Nat.le_trans h prev
    obtain ⟨step, checked⟩ := Valid.checkHeaderWithoutSeal_succ hv hSchedule (j := i + k) hk
    obtain ⟨maxLe, gapLe⟩ := blobSchedule_mono hd step
    -- Block `i + k` passed its own transition, which bounds its blob gas by its fork's maximum.
    obtain ⟨chain, _, config, ran⟩ :=
      Valid.stateTransition_of_pos hv (j := i + k) (by omega) (by omega)
    have used := blobGasUsed_le_of_stateTransition hd ran
    rw [config, chainBlobSchedule_of_forks hSchedule] at used
    have used' := Nat.le_trans used (Nat.mul_le_mul_left GAS_PER_BLOB maxLe)
    refine ⟨Nat.le_trans prev step, ?_⟩
    dsimp only at bound ⊢
    -- The final schedule also bounds the rise over the first k steps.
    have rise := Nat.mul_le_mul_left k (Nat.mul_le_mul_left GAS_PER_BLOB gapLe)
    have earlier := Nat.le_trans bound (Nat.add_le_add_left rise _)
    -- Add the rise allowed by the last child's header check.
    have excess := excessBlobGas_of_checkHeaderWithoutSeal (Nat.le_trans (by decide) hd)
      (Nat.le_trans hd step) checked
    erw [excess, Nat.succ_mul, ← Nat.add_assoc]
    simp only [expectedExcessBlobGas, parentExcessBlobGas, parentBlobGasUsed, hd, ↓reduceDIte]
    exact Nat.le_trans (calcExcessBlobGas_le _ _ used') (Nat.add_le_add_right earlier _)

-- A block whose blob price fits in a word gives each later block a price that fits too.
private theorem Valid.blobGasPrice_lt_two_pow_256
    (hv : v.Valid checkSeal)
    (hSchedule : ∀ number time, v.config.blobScheduleAt number time = none)
    {i k : Nat} (hi : 0 < i) (hk : i + k < v.canonical.length)
    (h : .dencun ≤ v.canonical[i].fork)
    (word : v.canonical[i].blobGasPrice v.config < 2 ^ 256) :
    v.canonical[i + k].blobGasPrice v.config < 2 ^ 256 := by
  induction k with
  | zero => exact word
  | succ k ih =>
    have inside : i + k < v.canonical.length := by omega
    obtain ⟨le, -⟩ := Valid.excessBlobGas_le_add_rise hv hSchedule hi inside h
    have hd : .dencun ≤ v.canonical[i + k].fork := Nat.le_trans h le
    have fits := ih inside h word
    rw [BlockRecord.blobGasPrice_of_forks hSchedule hd] at fits
    obtain ⟨step, checked⟩ := Valid.checkHeaderWithoutSeal_succ hv hSchedule (j := i + k) hk
    have hn := Nat.le_trans hd step
    have hLondon : .london ≤ v.canonical[i + k].fork := Nat.le_trans (by decide) hd
    -- Block `i + k` passed its own transition, so the fee it gives its child fits.
    obtain ⟨chain, _, config, ran⟩ := Valid.stateTransition_of_pos hv (j := i + k) (by omega) inside
    have next := stateTransition_expectedBlobBaseFee_lt ran
      (by rw [config]; exact chainBlobSchedule_of_forks hSchedule) (fun _ => fits) hLondon hn step
    erw [BlockRecord.blobGasPrice_of_forks hSchedule hn,
      excessBlobGas_of_checkHeaderWithoutSeal hLondon hn checked]
    exact next

-- Split the list at the one index that passes the filter.
private theorem filter_eq_singleton {α : Type} {xs : List α} {p : α → Bool} {i : Nat}
    (hi : i < xs.length) (pick : ∀ j (hj : j < xs.length), p xs[j] = true ↔ j = i) :
    xs.filter p = [xs[i]] := by
  conv =>
    lhs
    rw [← List.take_append_drop i xs, ← List.getElem_cons_drop hi]
  rw [List.filter_append, List.filter_cons_of_pos ((pick i hi).mpr rfl)]
  suffices (xs.take i).filter p = [] ∧ (xs.drop (i + 1)).filter p = [] by
    rw [this.1, this.2, List.nil_append]
  constructor <;> refine List.filter_eq_nil_iff.mpr fun x hx => ?_ <;>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  · rw [List.getElem_take, pick]
    simp at hj
    omega
  · rw [List.getElem_drop, pick]
    omega

/-- In a valid view, a one-block fee history at the head, with no percentile, starts with its price.

The second entry is the forecast for the next block. -/
theorem Valid.feeHistory_one_latest (hv : v.Valid checkSeal) :
    ∃ answer, v.feeHistory 1 (.tag .latest) [] = .ok answer ∧
      answer.baseFeePerBlobGas = [v.head.blobGasPrice v.config, v.blobBaseFee] := by
  have blocks : v.feeHistoryBlocks 1 v.head = [v.head] := by
    -- The head is the last canonical block.
    --
    -- Every earlier number fails the lower bound.
    have last := v.headIndex.isLt
    rw [feeHistoryBlocks, List.filter_append]
    have one : v.canonical.filter (fun r =>
        r.block.header.number ≤ v.head.block.header.number &&
          v.head.block.header.number < r.block.header.number + 1) = [v.head] := by
      rw [head_eq_getElem]
      apply filter_eq_singleton last
      intro j hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, hv.number]
      omega
    rw [one]
    -- The pending block, when present, fails the upper bound.
    cases hp : v.pending with
    | none => rfl
    | some p => simp [(hv.pending p hp).2.2.1]
  refine ⟨_, feeHistory_eq_ok.mpr ⟨rfl, v.head, rfl, rfl⟩, ?_⟩
  simp [blocks, blobBaseFee]

/-- Twice the blob price of a block covers the next 5 blocks from Pectra, and 3 at Dencun.

One block more allows 3 wei from 1 wei, and twice the price plus one wei covers 8 blocks (5).

The fork of the later block sets these lengths. -/
theorem Valid.blobFeeCap
    -- A valid view.
    (hv : v.Valid checkSeal)
    -- Its chain sets no blob schedule of its own, such as mainnet.
    (hSchedule : ∀ number time, v.config.blobScheduleAt number time = none)
    -- Block `i` is not the lowest block, whose blob gas is an input, and `i + k` is canonical.
    {i k : Nat} (hi : 0 < i) (inside : i + k < v.canonical.length)
    -- Block `i` is at Dencun or later.
    (hd : .dencun ≤ (v.canonical[i]'(by omega)).fork)
    -- Its blob price fits in a fee field.
    (word : (v.canonical[i]'(by omega)).blobGasPrice v.config < 2 ^ 256)
    -- Block `i + k` is at most 8 blocks later from Pectra, and 5 at Dencun.
    (len : k ≤ if v.canonical[i + k].fork ≥ .pectra then 8 else 5) :
    -- The blob price of block `i`.
    let fee := (v.canonical[i]'(by omega)).blobGasPrice v.config
    -- The number of blocks that twice that price covers.
    let short := if v.canonical[i + k].fork ≥ .pectra then 5 else 3
    -- The blob price of block `i + k` is at most the cap, which fits in a fee field.
    v.canonical[i + k].blobGasPrice v.config ≤ min (2 ^ 256 - 1)
      (if k ≤ short then 2 * fee else if k ≤ short + 1 then max 3 (2 * fee) else 2 * fee + 1) := by
  intro fee short
  obtain ⟨le, rise⟩ := Valid.excessBlobGas_le_add_rise hv hSchedule hi inside hd
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · exact Nat.le_sub_one_of_lt (Valid.blobGasPrice_lt_two_pow_256 hv hSchedule hi inside hd word)
  · dsimp only [fee, short]
    rw [BlockRecord.blobGasPrice_of_forks hSchedule hd,
      BlockRecord.blobGasPrice_of_forks hSchedule (Nat.le_trans hd le)]
    rw [BlockRecord.blobGasPrice_of_forks hSchedule hd] at word
    exact getBaseFeePerBlobGas_le_twice_of_rise hd le word rise len

end ChainView

end EthLib.Execution.Rpc
