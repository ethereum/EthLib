module

public import EthLib.Execution.Proofs.Fees.BlobBaseFeeBound

/-!
# Proofs: how fast the blob base fee can grow

A block raises the excess by at most `GAS_PER_BLOB * (max - target)` of its blob schedule.

From Pectra, 5 such rises at most double a fee below `2^256`, and 8 give at most twice plus 1 wei.

At Dencun, the same holds for 3 and 5 rises.

The bound reads the rounded loop of [EIP-4844][eip-4844-loop] term by term.

The parameters of each fork come from [EIP-4844], [EIP-7691], [EIP-8134] and [EIP-8135].

[eip-4844-loop]: https://eips.ethereum.org/EIPS/eip-4844#helpers
[EIP-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters
[EIP-7691]: https://eips.ethereum.org/EIPS/eip-7691#parameters
[EIP-8134]: https://eips.ethereum.org/EIPS/eip-8134#bpo1-parameters
[EIP-8135]: https://eips.ethereum.org/EIPS/eip-8135#bpo2-parameters
-/

public section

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
    -- Clear the next divisor.
    --
    -- The induction hypothesis controls the part multiplied by x.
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

/-- A shift by `r` multiplies the sum by at most `(F + 2 * k) / (F - r)` when `2 * k + r ≤ F`.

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

-- Within 179 update fractions, the loop has stopped after 768 terms.
private theorem accum_768_eq_zero {x F : Nat} (hd : 0 < F) (hf : F.log2 ≤ 23) (hx : x ≤ 179 * F) :
    accum 1 x F 768 = 0 := by
  apply accum_eq_zero_of_steps_le hd
  rw [Nat.one_mul]
  have a : (2 * x + F - 1) / F < 359 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have b : (x + F - 1) / F < 180 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  omega

-- Compare the two rounded prices by rounding only once at each endpoint.
private theorem mul_div_lt_mul_div_add_one {a b d p q : Nat} (hd : 0 < d) (hq : 0 < q)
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
  rw [fakeExponential_eq_partialSum (accum_768_eq_zero hd hf (x := x + 8 * r) (by omega)),
    fakeExponential_eq_partialSum (accum_768_eq_zero hd hf (x := x) (by omega))]
  apply mul_div_lt_mul_div_add_one hd hq
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < F - r by omega) (n := 8))
  rw [Nat.mul_left_comm, Nat.mul_left_comm _ q]
  apply Nat.le_trans (Nat.mul_le_mul_left p (partialSum_shifts_le _ 8 hk hd))
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ratio

-- The update fraction of the fork schedules never falls, so a later fork never raises the fee.
private theorem getBaseFeePerBlobGas_blobSchedule_le {a b : Fork} (ha : .dencun ≤ a) (le : a ≤ b)
    (x : Nat) :
    getBaseFeePerBlobGas (blobSchedule b (Nat.le_trans ha le)) x ≤
      getBaseFeePerBlobGas (blobSchedule a ha) x := by
  apply fakeExponential_le_of_denominator_le
  unfold blobSchedule
  repeat' split
  all_goals first | decide | exact absurd (Nat.le_trans ‹_› le) ‹_›

-- Each window splits its total rise into eight equal shifts that meet its ratio.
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

/-- Over `k` largest rises of the excess, a blob base fee below `2^256` at most doubles.

That holds up to 5 rises from Pectra, and up to 3 at Dencun: the fork of the last fee counts.

One rise more allows a fee of 3 wei from a fee of 1 wei.

Up to 8 rises (5 at Dencun), the fee is at most twice the first fee plus one wei. -/
theorem getBaseFeePerBlobGas_le_twice_of_rise
    -- Start at Dencun or later and allow upgrades.
    {a b : Fork} (ha : .dencun ≤ a) (le : a ≤ b)
    -- The starting price fits in a fee field: the proof then reads only the first 768 terms.
    {x y k : Nat} (word : getBaseFeePerBlobGas (blobSchedule a ha) x < 2 ^ 256)
    -- The excess rises by at most `k` times the limit of the last schedule.
    (rise : let s := blobSchedule b (Nat.le_trans ha le)
            y ≤ x + k * (GAS_PER_BLOB * (s.max.toNat - s.target.toNat)))
    -- At most 8 steps from Pectra and 5 at Dencun, by the fork of the last block.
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
  have low := getBaseFeePerBlobGas_blobSchedule_le ha le x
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
