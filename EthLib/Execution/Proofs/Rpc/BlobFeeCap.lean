module

public import EthLib.Execution.Proofs.Rpc.Fees
import EthLib.Execution.Proofs.Blocks.BlobBaseFeeChain
import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
import EthLib.Execution.Proofs.Fees.BlobBaseFeeBound
import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: how long a blob fee cap lasts

A one-block [fee history] gives a cap covering eight later blocks from Pectra (five on Dencun).

The bound follows [EIP-4844] blob fee accounting and [EIP-7918] excess updates from Fusaka.

[fee history]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/fee_market.yaml
[EIP-4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[EIP-7918]: https://eips.ethereum.org/EIPS/eip-7918#functions
-/

open EthLib.Base EthLib.Execution EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.Blocks EthLib.Execution.Rpc EthLib.Execution.Transactions
open EthLib.Execution.Rpc.ChainView

namespace EthLib.Execution.Fees.BlobBaseFee

open EthLib.Base

/-- The next accumulator plus one, multiplied by its divisor, bounds the dividend. -/
private theorem accum_mul_le_next (x k : Nat) {F : Nat} (hd : 0 < F) :
    x * accum 1 x F k ≤ F * (k + 1) * (accum 1 x F (k + 1) + 1) := by
  rw [accum, Nat.mul_comm x, Nat.mul_comm (F * (k + 1)), Nat.add_mul, Nat.one_mul]
  exact Nat.le_of_lt (Nat.lt_div_mul_add (Nat.mul_pos hd (Nat.succ_pos k)))

/-- Every nonempty sum starts with the update fraction. -/
private theorem le_partialSum_succ (x F k : Nat) : F ≤ partialSum 1 x F (k + 1) := by
  have le := partialSum_le_of_le (factor := 1) (numerator := x) (denominator := F)
    (show 1 ≤ k + 1 by omega)
  simpa only [partialSum, accum, Nat.one_mul, Nat.zero_add] using le

/-- Multiplying the sum by the excess shifts each term forward by one place.

Each of the `k` divisors is at most `k * F`, and each division loses less than one unit.

The shifted sum omits the first term `F`, which gives the term `k * F^2` on the left. -/
private theorem mul_partialSum_le_next (x k : Nat) {F : Nat} (hd : 0 < F) :
    x * partialSum 1 x F k + k * F ^ 2 ≤ k * F * (partialSum 1 x F (k + 1) + k) := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    change x * (partialSum 1 x F k + accum 1 x F k) + (k + 1) * F ^ 2 ≤
      (k + 1) * F * (partialSum 1 x F (k + 1) + accum 1 x F (k + 1) + (k + 1))
    have start := Nat.mul_le_mul_left F (le_partialSum_succ x F k)
    linarith only [ih, accum_mul_le_next x k hd, start, Nat.zero_le (k * F)]

/-- Bound a term of the blob fee loop at excess `x + r` by the same term at excess `x`.

After scaling by `F`, the extra numerator costs `r` times the preceding term at `x + r`.

Twice the sum at `x` up to that preceding term covers the rounding errors. -/
private theorem accum_shift_le (x : Nat) {F r k : Nat} (hk : 2 * k + r ≤ F) (hd : 0 < F) :
    F * accum 1 (x + r) F (k + 1) ≤ F * accum 1 x F (k + 1) +
      r * accum 1 (x + r) F k + 2 * partialSum 1 x F (k + 1) := by
  induction k with
  | zero =>
    have first (n : Nat) : accum 1 n F 1 = n := by
      simp only [accum, Nat.one_mul, Nat.zero_add, Nat.mul_one]
      rw [Nat.mul_comm F, Nat.mul_div_cancel _ hd]
    rw [first, first, accum, Nat.one_mul, Nat.mul_add, Nat.mul_comm r]
    exact Nat.le_add_right _ _
  | succ k ih =>
    -- Clear the next divisor. The induction hypothesis controls the part multiplied by x.
    have shift := Nat.mul_le_mul_left x (ih (by omega))
    have next : F * (k + 1 + 1) * accum 1 (x + r) F (k + 1 + 1) ≤
        (x + r) * accum 1 (x + r) F (k + 1) := by
      rw [accum, Nat.mul_comm (F * (k + 1 + 1)), Nat.mul_comm (x + r)]
      exact Nat.div_mul_le_self _ _
    -- Both terms on the right of the induction hypothesis advance by one place.
    have old := Nat.mul_le_mul_left F (accum_mul_le_next x (k + 1) hd)
    have prev := Nat.mul_le_mul_left r (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right x r)) (accum_mul_le_next (x + r) k hd))
    -- The omitted first term covers rounding in the shifted sum and both divisions.
    have rounding : (k + 1 + 1) * F + (k + 1) * r + 2 * (k + 1) ^ 2 ≤
        2 * (k + 1) * F + 2 * partialSum 1 x F (k + 1 + 1) := by
      linarith only [Nat.mul_le_mul_left (k + 1) hk, le_partialSum_succ x F (k + 1),
        Nat.zero_le F]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd (Nat.succ_pos (k + 1)))
    linarith only [Nat.mul_le_mul_left F next, shift, old, prev,
      mul_partialSum_le_next x (k + 1) hd, Nat.mul_le_mul_left F rounding]

/-- Summing the term bounds uses one fewer term in the sum multiplied by `r`.

Each of the `k` rounding bounds uses at most the full sum at the original excess. -/
private theorem partialSum_shift_lag_le (x : Nat) {F r k : Nat} (hk : 2 * k + r ≤ F) (hd : 0 < F) :
    F * partialSum 1 (x + r) F (k + 1) ≤ F * partialSum 1 x F (k + 1) +
      r * partialSum 1 (x + r) F k + 2 * k * partialSum 1 x F (k + 1) := by
  induction k with
  | zero => simp [partialSum, accum]
  | succ k ih =>
    have step := accum_shift_le x (r := r) (k := k) (by omega) hd
    have growth := partialSum_le_of_le (factor := 1) (numerator := x) (denominator := F)
      (Nat.le_succ (k + 1))
    have old := Nat.mul_le_mul_left (2 * (k + 1)) growth
    have extend (n i : Nat) :
        partialSum 1 n F (i + 1) = partialSum 1 n F i + accum 1 n F i := rfl
    have add := congrArg (F * ·) (extend x (k + 1))
    rw [extend (x + r) (k + 1)]
    have prev := congrArg (r * ·) (extend (x + r) k)
    linarith only [ih (by omega), step, old, add, prev]

/-- A shift by `r` multiplies the sum by at most `(F + 2 * k) / (F - r)` for `r < F`.

This compares the integer sums before the last division by the update fraction `F`. -/
private theorem partialSum_shift_le (x : Nat) {F r k : Nat} (hk : 2 * k + r ≤ F) (hd : 0 < F) :
    (F - r) * partialSum 1 (x + r) F k ≤ (F + 2 * k) * partialSum 1 x F k := by
  cases k with
  | zero => simp [partialSum]
  | succ k =>
    have sum := partialSum_shift_lag_le x (F := F) (r := r) (k := k) (by omega) hd
    have le := partialSum_le_of_le (factor := 1) (numerator := x + r) (denominator := F)
      (Nat.le_succ k)
    rw [Nat.sub_mul]
    apply Nat.sub_le_iff_le_add.mpr
    linarith only [sum, Nat.mul_le_mul_left r le, Nat.zero_le (partialSum 1 x F (k + 1))]

/-- At fixed excess, a larger update fraction never raises the blob fee. -/
private theorem fakeExponential_one_anti {n d e : Nat} (hd : 0 < d) (he : 0 < e) (hde : d ≤ e) :
    fakeExponential 1 n e he ≤ fakeExponential 1 n d hd := by
  -- The second term is n at both fractions. Each later divisor only grows.
  have term (i : Nat) : accum 1 n e (i + 1) ≤ accum 1 n d (i + 1) := by
    induction i with
    | zero =>
      simp only [accum, Nat.one_mul, Nat.zero_add, Nat.mul_one, Nat.mul_comm e n,
        Nat.mul_comm d n, Nat.mul_div_cancel _ he, Nat.mul_div_cancel _ hd, Nat.le_refl]
    | succ i ih =>
      rw [accum, accum]
      exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right n ih))
        (Nat.div_le_div_left (Nat.mul_le_mul_right _ hde) (Nat.mul_pos hd (by omega)))
  -- Separate the first term, which contributes exactly one after division.
  have sums (i : Nat) : ∃ a b, partialSum 1 n e (i + 1) = e + a ∧
      partialSum 1 n d (i + 1) = d + b ∧ a ≤ b := by
    induction i with
    | zero => exact ⟨0, 0, by simp [partialSum, accum]⟩
    | succ i ih =>
      obtain ⟨a, b, ha, hb, le⟩ := ih
      refine ⟨_, _, ?_, ?_, Nat.add_le_add le (term i)⟩
      · rw [partialSum, ha, Nat.add_assoc]
      · rw [partialSum, hb, Nat.add_assoc]
  let k := max (fakeExponentialFuel 1 n d) (fakeExponentialFuel 1 n e)
  obtain ⟨a, b, ha, hb, le⟩ := sums k
  have de : accum 1 n e (k + 1) = 0 := accum_eq_zero_of_fuel_le (by unfold k; omega)
  have dd : accum 1 n d (k + 1) = 0 := accum_eq_zero_of_fuel_le (by unfold k; omega)
  rw [fakeExponential_eq_partialSum de, fakeExponential_eq_partialSum dd, ha, hb,
    Nat.add_div_left _ he, Nat.add_div_left _ hd]
  exact Nat.add_le_add_right ((Nat.div_le_div_right le).trans (Nat.div_le_div_left hde hd)) 1

/-- Iterating the shift estimate before the final division avoids one rounding per step. -/
private theorem partialSum_shifts_le (x n : Nat) {F r k : Nat} (hk : 2 * k + r ≤ F) (hd : 0 < F) :
    (F - r) ^ n * partialSum 1 (x + n * r) F k ≤
      (F + 2 * k) ^ n * partialSum 1 x F k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (partialSum_shift_le _ hk hd))
    rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.pow_succ, Nat.mul_right_comm _ (F + 2 * k)]
    exact Nat.mul_le_mul_right _ ih

-- Both ends lie within 179 update fractions. The loop has stopped after 768 terms.
private theorem zero_at_768 {x F : Nat} (hd : 0 < F) (hf : F.log2 ≤ 23) (hx : x ≤ 179 * F) :
    accum 1 x F 768 = 0 := by
  apply accum_eq_zero_of_steps_le hd
  rw [Nat.one_mul]
  have a : (2 * x + F - 1) / F < 359 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have b : (x + F - 1) / F < 180 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  omega

-- Compare the two rounded prices by rounding only once at each endpoint.
private theorem div_ratio {a b d p q : Nat} (hd : 0 < d) (hq : 0 < q)
    (h : p * b ≤ q * a) : p * (b / d) < q * (a / d + 1) := by
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left p (Nat.div_mul_le_self _ _)) h)
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_div_mul_add hd) hq)

/-- Eight equal shifts bound the growth of the integer fee loop.

Each shift costs a factor of at most `(F + 1536) / (F - r)` on the first 768 terms. -/
private theorem fakeExponential_shift_ratio {x y F r p q : Nat}
    (hd : 0 < F) (hf : F.log2 ≤ 23) (hx : x ≤ 178 * F)
    (hy : y ≤ x + 8 * r) (hr : 8 * r ≤ F) (hk : 2 * 768 + r ≤ F)
    (hq : 0 < q) (ratio : p * (F + 2 * 768) ^ 8 ≤ q * (F - r) ^ 8) :
    p * fakeExponential 1 y F hd < q * (fakeExponential 1 x F hd + 1) := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (fakeExponential_mono hy))
  rw [fakeExponential_eq_partialSum (zero_at_768 hd hf (x := x + 8 * r) (by omega)),
    fakeExponential_eq_partialSum (zero_at_768 hd hf (x := x) (by omega))]
  apply div_ratio hd hq
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < F - r by omega) (n := 8))
  rw [Nat.mul_left_comm, Nat.mul_left_comm _ q]
  apply Nat.le_trans (Nat.mul_le_mul_left p (partialSum_shifts_le _ 8 hk hd))
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ratio

-- In the default schedules, raising the fork cannot lower the update fraction.
private theorem fee_default_le {a b : Fork} (ha : .dencun ≤ a) (le : a ≤ b) (x : Nat) :
    getBaseFeePerBlobGas (blobSchedule b (Nat.le_trans ha le)) x ≤
      getBaseFeePerBlobGas (blobSchedule a ha) x := by
  apply fakeExponential_one_anti
  unfold blobSchedule
  repeat' split
  all_goals first | decide | exact absurd (Nat.le_trans ‹_› le) ‹_›

-- The three ratios hold with eight shifts of the maximum total rise divided by eight.
private theorem fee_window_constants {f : Fork} (h : .dencun ≤ f) :
    -- Use the schedule of the last block for the whole interval.
    let s := blobSchedule f h
    let F := s.baseFeeUpdateFraction
    -- A shift by r increases the integer sum by a factor of at most (F + 1536) / (F - r).
    let fits := fun n p q : Nat =>
      let gap := GAS_PER_BLOB * (s.max.toNat - s.target.toNat)
      let r := n * gap / 8
      n * gap = 8 * r ∧ 8 * r ≤ F ∧ 2 * 768 + r ≤ F ∧
        p * (F + 2 * 768) ^ 8 ≤ q * (F - r) ^ 8
    -- The shortest interval allows doubling even when the opening price is one wei.
    let short := if f ≥ .pectra then 5 else 3
    F.log2 ≤ 23 ∧ blobBaseFeeOverflowExcess f h ≤ 178 * F ∧
      fits short 2 3 ∧ fits (short + 1) 3 5 ∧ fits (if f ≥ .pectra then 8 else 5) 1 2 := by
  unfold blobSchedule blobBaseFeeOverflowExcess
  by_cases hp : f ≥ .pectra
  · by_cases h2 : f ≥ .bpo2
    · simp only [hp, h2, ↓reduceIte]
      decide
    by_cases h1 : f ≥ .bpo1 <;> simp only [hp, h1, h2, ↓reduceIte] <;> decide
  · have h1 : ¬ f ≥ .bpo1 := fun h1 => hp (Nat.le_trans (by decide) h1)
    have h2 : ¬ f ≥ .bpo2 := fun h2 => hp (Nat.le_trans (by decide) h2)
    simp only [hp, h1, h2, ↓reduceIte]
    decide

/-- Bound the last price by twice the first, with at most one extra wei per blob gas. -/
theorem getBaseFeePerBlobGas_window
    -- Start at Dencun or later and allow upgrades.
    {a b : Fork} (ha : .dencun ≤ a) (le : a ≤ b)
    -- The starting price fits in a transaction fee field.
    {x y k : Nat} (word : getBaseFeePerBlobGas (blobSchedule a ha) x < 2 ^ 256)
    -- Each step raises the excess by at most the limit of the last schedule.
    (rise : let s := blobSchedule b (Nat.le_trans ha le)
            y ≤ x + k * (GAS_PER_BLOB * (s.max.toNat - s.target.toNat)))
    -- Count the steps between the prices.
    (len : k ≤ if b ≥ .pectra then 8 else 5) :
    -- The shorter intervals need a smaller cap.
    let price := getBaseFeePerBlobGas (blobSchedule a ha) x
    let short := if b ≥ .pectra then 5 else 3
    getBaseFeePerBlobGas (blobSchedule b (Nat.le_trans ha le)) y ≤
      if k ≤ short then 2 * price else if k ≤ short + 1 then max 3 (2 * price)
      else 2 * price + 1 := by
  have hb := Nat.le_trans ha le
  let s := blobSchedule b hb
  let F := s.baseFeeUpdateFraction
  let gap := GAS_PER_BLOB * (s.max.toNat - s.target.toNat)
  obtain ⟨hf, top, first, second, third⟩ := fee_window_constants hb
  have low := fee_default_le ha le x
  have hx := Nat.le_trans (Nat.le_of_lt
    ((getBaseFeePerBlobGas_blobSchedule_lt_iff hb x).mp (Nat.lt_of_le_of_lt low word))) top
  have compare {n p q : Nat} (steps : k ≤ n) (pos : 0 < q)
      (ok : let r := n * gap / 8
            n * gap = 8 * r ∧ 8 * r ≤ F ∧ 2 * 768 + r ≤ F ∧
              p * (F + 2 * 768) ^ 8 ≤ q * (F - r) ^ 8) :
      p * getBaseFeePerBlobGas (blobSchedule b hb) y <
        q * (getBaseFeePerBlobGas (blobSchedule a ha) x + 1) := by
    obtain ⟨eq, hr, hk, ratio⟩ := ok
    have hy := Nat.le_trans rise (Nat.add_le_add_left (Nat.mul_le_mul_right gap steps) x)
    rw [eq] at hy
    exact Nat.lt_of_lt_of_le
      (fakeExponential_shift_ratio s.baseFeeUpdateFraction_pos hf hx hy hr hk pos ratio)
      (Nat.mul_le_mul_left q (Nat.add_le_add_right low 1))
  have one : 1 ≤ getBaseFeePerBlobGas (blobSchedule a ha) x := le_getBaseFeePerBlobGas _ _
  dsimp only
  by_cases hk : k ≤ if b ≥ .pectra then 5 else 3
  · rw [ite_eq_left hk]
    have := compare hk (by decide : 0 < 3) first
    omega
  rw [ite_eq_right hk]
  by_cases hs : k ≤ (if b ≥ .pectra then 5 else 3) + 1
  · rw [ite_eq_left hs]
    have := compare hs (by decide : 0 < 5) second
    omega
  rw [ite_eq_right hs]
  have := compare len (by decide : 0 < 2) third
  omega

end EthLib.Execution.Fees.BlobBaseFee

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Fees.BlobBaseFee

private theorem schedule_default {config : ChainConfig} (hConfig : config.blobSchedules = [])
    {fork : Fork} {number time : Nat} :
    chainBlobSchedule config fork number time = blobSchedule fork :=
  chainBlobSchedule_of_none (by simp [ChainConfig.blobScheduleAt, hConfig])

/-- From Dencun, the recorded blob price uses the excess and the default fork schedule. -/
private theorem BlockRecord.blobGasPrice_of_default {r : BlockRecord} {config : ChainConfig}
    (hConfig : config.blobSchedules = []) (h : .dencun ≤ r.fork) :
    r.blobGasPrice config = getBaseFeePerBlobGas (blobSchedule r.fork h)
      (r.block.header.excessBlobGas h).toNat := by
  simp [BlockRecord.blobGasPrice, Transactions.blobGasPriceOf, Evm.BlockEnvironment.blobBaseFee,
    blockEnvironment, h, schedule_default hConfig]

namespace ChainView

-- Both the maximum and the difference between maximum and target grow or stay the same.
private theorem schedule_mono {a b : Fork} (h : .dencun ≤ a) (le : a ≤ b) :
    let first := blobSchedule a h
    let last := blobSchedule b (Nat.le_trans h le)
    first.max.toNat ≤ last.max.toNat ∧
      first.max.toNat - first.target.toNat ≤ last.max.toNat - last.target.toNat := by
  unfold blobSchedule
  repeat' split
  all_goals first | decide | exact absurd (Nat.le_trans ‹_› le) ‹_›

variable {v : ChainView} {checkSeal : Bool}

-- Every block but the lowest has passed a transition that limits its blob gas.
private theorem Valid.used_le (hv : v.Valid checkSeal) (hConfig : v.config.blobSchedules = [])
    {i : Nat} (hi : 0 < i) (inside : i < v.canonical.length) (h : .dencun ≤ v.canonical[i].fork) :
    (v.canonical[i].block.header.blobGasUsed h).toNat ≤
      GAS_PER_BLOB * (blobSchedule v.canonical[i].fork h).max.toNat := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ hi)
  | succ j =>
    simpa only [chainAt, schedule_default hConfig] using
      blobGasUsed_le_of_stateTransition h (hv.follows j inside).1

/-- A window starting after the lowest block adds at most the last schedule's bound per step.

The lowest block is an input, so its blob gas need not meet its fork's limit. -/
private theorem Valid.excessBlobGas_window
    -- A valid chain view that uses the default blob schedule at each fork.
    (hv : v.Valid checkSeal) (hConfig : v.config.blobSchedules = [])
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
    -- Recover the checked header and its actual canonical parent.
    obtain ⟨run, -⟩ := stateTransition_steps (hv.follows (i + k) hk).1
    obtain ⟨parent, found, step, checked⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
    rw [chainAt_getLast, Option.some.injEq] at found
    subst parent
    simp only [BlockRecord.recent, chainAt, schedule_default hConfig] at step checked
    obtain ⟨maxLe, gapLe⟩ := schedule_mono hd step
    have used := Nat.le_trans (Valid.used_le hv hConfig (by omega) (by omega) hd)
      (Nat.mul_le_mul_left GAS_PER_BLOB maxLe)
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
    exact Nat.le_trans (calcExcessBlobGas_le _ _ used) (Nat.add_le_add_right earlier _)

end ChainView

end EthLib.Execution.Rpc

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Execution.State (TransactionState)

private theorem failIf_error {c : Bool} {e e' : InclusionError} :
    failIf c e = .error e' ↔ c = true ∧ e = e' := by
  cases c <;> simp [failIf]

/-- Covering the block's blob price excludes rejection for a low blob fee cap.

The other checks of the transaction can still fail. -/
theorem BlockRecord.checkInclusion_ne_insufficientMaxFeePerBlobGas
    {r : BlockRecord} {config : ChainConfig} {tx : BlobTransaction}
    (h : r.blobGasPrice config ≤ tx.maxFeePerBlobGas.toNat)
    (hashes : List Hash32) (used : BlockGas) (state : TransactionState) (a b : Nat) :
    checkInclusion config.chainId (blockEnvironment config hashes r.block.header)
      used state (.blob tx) ≠ .error (.insufficientMaxFeePerBlobGas a b) := by
  -- Recent hashes have no effect on the blob price.
  have cap : ¬ (Transaction.blob tx).maxFeePerBlobGas <
      blobGasPriceOf (blockEnvironment config hashes r.block.header) :=
    Nat.not_lt.mpr h
  -- The execution, state and blob gas limits each have a separate capacity check.
  have gas : checkBlockGas (blockEnvironment config hashes r.block.header) used (.blob tx) ≠
      .error (.insufficientMaxFeePerBlobGas a b) := by
    intro bad
    rcases bind_eq_error bad with bad | ⟨_, _, bad⟩
    · nomatch (failIf_error.mp bad).2
    rcases bind_eq_error bad with bad | ⟨_, _, bad⟩ <;> nomatch (failIf_error.mp bad).2
  by_cases rule : r.fork ≥ .glamsterdam <;>
    simp [checkInclusion, rule, gas, checkSender, bind_eq_error_iff,
      failIf_error, pure, Except.pure, cap]

end EthLib.Execution.Rpc

namespace EthLib.Execution.Rpc.ChainView

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Fees.BlobBaseFee

variable {v : ChainView} {checkSeal : Bool}

-- The price of a parent with any blob fits, even after doubling.
private theorem Valid.paid (hv : v.Valid checkSeal) (cfg : v.config.blobSchedules = [])
    {i : Nat} (hi : 0 < i) (inside : i < v.canonical.length) (hd : .dencun ≤ v.canonical[i].fork)
    (used : 0 < (v.canonical[i].block.header.blobGasUsed hd).toNat) :
    2 * v.canonical[i].blobGasPrice v.config < 2 ^ 256 := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ hi)
  | succ j =>
    have paid := stateTransition_gasPerBlob_mul_blobBaseFee_lt_two_pow_256 hd
      (hv.follows j inside).1 used
    simp only [chainAt, schedule_default cfg, GAS_PER_BLOB] at paid
    rw [BlockRecord.blobGasPrice_of_default cfg hd]
    omega

-- A parent without blobs cannot raise the price. Otherwise one blob cost fits a balance.
private theorem Valid.blobGasPrice_fits
    (hv : v.Valid checkSeal) (cfg : v.config.blobSchedules = [])
    {i k : Nat} (hi : 0 < i) (hk : i + k < v.canonical.length)
    (h : .dencun ≤ v.canonical[i].fork)
    (word : v.canonical[i].blobGasPrice v.config < 2 ^ 256) :
    v.canonical[i + k].blobGasPrice v.config < 2 ^ 256 := by
  induction k with
  | zero => exact word
  | succ k ih =>
    have inside : i + k < v.canonical.length := by omega
    obtain ⟨le, -⟩ := Valid.excessBlobGas_window hv cfg hi inside h
    have hd : .dencun ≤ v.canonical[i + k].fork := Nat.le_trans h le
    have fits := ih inside h word
    obtain ⟨step, rise⟩ := Valid.excessBlobGas_window hv cfg
      (i := i + k) (k := 1) (by omega) hk hd
    have hn := Nat.le_trans hd step
    erw [BlockRecord.blobGasPrice_of_default cfg hn]
    rcases Nat.eq_zero_or_pos (v.canonical[i + k].block.header.blobGasUsed hd).toNat with z | pos
    · obtain ⟨run, -⟩ := stateTransition_steps (hv.follows (i + k) hk).1
      obtain ⟨p, found, step', ok⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
      rw [chainAt_getLast, Option.some.injEq] at found
      subst p
      simp only [BlockRecord.recent, chainAt, schedule_default cfg] at step' ok
      have eq := excessBlobGas_of_checkHeaderWithoutSeal (Nat.le_trans (by decide) hd) hn ok
      rw [BlockRecord.blobGasPrice_of_default cfg hd] at fits
      apply Nat.lt_of_le_of_lt _ fits
      apply Nat.le_trans _ (fee_default_le hd step _)
      apply getBaseFeePerBlobGas_mono
      erw [eq]
      simp only [expectedExcessBlobGas, parentExcessBlobGas, parentBlobGasUsed, hd, ↓reduceDIte, z]
      exact calcExcessBlobGas_le_add _ 0 _
    · have paid := Valid.paid hv cfg (by omega) inside hd pos
      rw [BlockRecord.blobGasPrice_of_default cfg hd] at paid fits
      have bound := getBaseFeePerBlobGas_window hd step (k := 1) fits rise (by split <;> decide)
      have first : 1 ≤ (if v.canonical[i + k + 1].fork ≥ .pectra then 5 else 3 : Nat) := by
        split <;> decide
      dsimp only at bound
      rw [ite_eq_left first] at bound
      exact Nat.lt_of_le_of_lt bound paid

end EthLib.Execution.Rpc.ChainView

namespace EthLib.Execution.Rpc.ChainView

-- Split the list at the one index that passes the filter.
private theorem filter_at {α : Type} {xs : List α} {p : α → Bool} {i : Nat}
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

/-- A one-block fee history at the head quotes the observed price first. -/
theorem Valid.latest_blobGasPrice {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) :
    ∃ answer, v.feeHistory 1 (.tag .latest) [] = .ok answer ∧
      answer.baseFeePerBlobGas = [v.head.blobGasPrice v.config, v.blobBaseFee] := by
  have blocks : v.feeHistoryBlocks 1 v.head = [v.head] := by
    -- The head is the last canonical block. Every earlier number fails the lower bound.
    have last := v.headIndex.isLt
    rw [feeHistoryBlocks, List.filter_append]
    have one : v.canonical.filter (fun r =>
        r.block.header.number ≤ v.head.block.header.number &&
          v.head.block.header.number < r.block.header.number + 1) = [v.head] := by
      rw [head_eq_getElem]
      apply filter_at last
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

end EthLib.Execution.Rpc.ChainView

namespace EthLib.Execution.Rpc.ChainView

open EthLib.Base
open EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions

-- The old and new views can store different receipts for the same recent block.
private theorem price_of_recent {v w : ChainView} {r : BlockRecord}
    (old : w.config.blobSchedules = []) (cfg : v.config.blobSchedules = [])
    (h : .dencun ≤ w.head.fork) (kept : r.recent = w.head.recent) :
    .dencun ≤ r.fork ∧ r.blobGasPrice v.config = w.head.blobGasPrice w.config := by
  have sameFork : r.fork = w.head.fork := congrArg RecentBlock.fork kept
  have d : .dencun ≤ r.fork := sameFork.symm ▸ h
  refine ⟨d, ?_⟩
  rw [BlockRecord.blobGasPrice_of_default cfg d, BlockRecord.blobGasPrice_of_default old h]
  have eq (a b : RecentBlock) (same : a = b) (ha : .dencun ≤ a.fork) (hb : .dencun ≤ b.fork) :
      getBaseFeePerBlobGas (blobSchedule a.fork ha) (a.header.excessBlobGas ha).toNat =
      getBaseFeePerBlobGas (blobSchedule b.fork hb) (b.header.excessBlobGas hb).toNat := by
    subst b
    rfl
  exact eq _ _ kept d h

/-- A one-block history at the head gives a blob fee cap that covers later blocks. -/
theorem Valid.blobFeeCap
    -- Query a valid view with the default schedules.
    {w : ChainView} {check : Bool} (hw : w.Valid check)
    -- Use the fee rules of the fork.
    (old : w.config.blobSchedules = [])
    -- The head already has blob fees.
    (hd : .dencun ≤ w.head.fork)
    -- The observed price fits in a transaction field.
    (word : w.head.blobGasPrice w.config < 2 ^ 256) :
    -- The first entry is the observed fee. The second is the forecast.
    ∃ (answer : FeeHistory) (fee : Nat),
      w.feeHistory 1 (.tag .latest) [] = .ok answer ∧
      answer.baseFeePerBlobGas = [fee, w.blobBaseFee] ∧ 1 ≤ fee ∧
      -- Consider any valid view that retains that head after its input block.
      ∀ {v : ChainView} {checked : Bool}, v.Valid checked → v.config.blobSchedules = [] →
        ∀ {i k : Nat} (seen : i < v.canonical.length) (inside : i + k < v.canonical.length),
        0 < i → (v.canonical[i]'seen).recent = w.head.recent →
        -- Count k transitions to the block where the transaction might enter.
        let last := v.canonical[i + k]'inside
        k ≤ (if last.fork ≥ .pectra then 8 else 5) →
        -- The endpoint fork sets the lengths of the three intervals.
        let short := if last.fork ≥ .pectra then 5 else 3
        let cap := min (2 ^ 256 - 1)
          (if k ≤ short then 2 * fee else if k ≤ short + 1 then max 3 (2 * fee)
           else 2 * fee + 1)
        -- The later price fits the cap even if the cap reaches the field limit.
        last.blobGasPrice v.config ≤ cap ∧
        -- The ordinary inclusion check cannot reject the transaction on this ground.
        ∀ tx : BlobTransaction, cap ≤ tx.maxFeePerBlobGas.toNat →
          ∀ hashes used state a b,
            checkInclusion v.config.chainId (blockEnvironment v.config hashes last.block.header)
              used state (.blob tx) ≠ .error (.insufficientMaxFeePerBlobGas a b) := by
  obtain ⟨answer, reply, fees⟩ := Valid.latest_blobGasPrice hw
  refine ⟨answer, w.head.blobGasPrice w.config, reply, fees, ?_, ?_⟩
  · rw [BlockRecord.blobGasPrice_of_default old hd]
    exact le_getBaseFeePerBlobGas _ _
  intro v checked hv cfg i k seen inside hi kept last len short cap
  obtain ⟨h, same⟩ := price_of_recent (v := v) old cfg hd kept
  rw [← same] at word
  obtain ⟨le, rise⟩ := Valid.excessBlobGas_window hv cfg hi inside h
  have price : last.blobGasPrice v.config ≤ cap := by
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · exact Nat.le_sub_one_of_lt (Valid.blobGasPrice_fits hv cfg hi inside h word)
    · dsimp only [short, last]
      rw [← same, BlockRecord.blobGasPrice_of_default cfg h,
        BlockRecord.blobGasPrice_of_default cfg (Nat.le_trans h le)]
      rw [BlockRecord.blobGasPrice_of_default cfg h] at word
      exact getBaseFeePerBlobGas_window h le word rise len
  exact ⟨price, fun _ bound =>
    BlockRecord.checkInclusion_ne_insufficientMaxFeePerBlobGas (Nat.le_trans price bound)⟩

end EthLib.Execution.Rpc.ChainView
