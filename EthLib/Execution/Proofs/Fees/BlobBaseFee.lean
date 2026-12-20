module

public import EthLib.Execution.Fees.BlobBaseFee
public import EthLib.Base.Proofs.ChainConfig.Networks
public import EthLib.Base.Proofs.Fork

/-!
# Proofs: `BlobBaseFee`

- The loop of `fake_exponential` stops before its bound.
- The base fee per blob gas is monotone in the excess, and at least 1.
- Under each mainnet blob schedule, it is below `2^256` exactly below a given excess.
- At every fork, the excess rises by at most `GAS_PER_BLOB * (max - target)` per block.
- Under every blob schedule, the excess grows with the blob gas of the parent.
-/

@[expose] public section

namespace EthLib.Execution.Fees.BlobBaseFee

open EthLib.Base

/-! ## The accumulator -/

/-- The accumulator of `fake_exponential` after `k` steps of its loop.

It is the `k`-th Taylor term times `factor * denominator`, rounded down at each step. -/
def accum (factor numerator denominator : Nat) : Nat → Nat
  | 0 => factor * denominator
  | k + 1 => accum factor numerator denominator k * numerator / (denominator * (k + 1))

/-- The sum of the first `k` accumulators: the output of the loop after `k` steps. -/
def partialSum (factor numerator denominator : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => partialSum factor numerator denominator k + accum factor numerator denominator k

/-- Once the accumulator is 0, it stays 0. -/
theorem accum_eq_zero_of_le {factor numerator denominator k m : Nat}
    (h : accum factor numerator denominator k = 0) (hkm : k ≤ m) : accum factor numerator denominator m = 0 := by
  induction m with
  | zero =>
    rw [Nat.le_zero.mp hkm] at h
    exact h
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | heq
    · rw [accum, ih (Nat.le_of_lt_succ hlt), Nat.zero_mul, Nat.zero_div]
    · rw [← heq]
      exact h

/-- Once the accumulator is 0, the sum stops growing. -/
theorem partialSum_eq_of_le {factor numerator denominator k m : Nat}
    (h : accum factor numerator denominator k = 0) (hkm : k ≤ m) :
    partialSum factor numerator denominator m = partialSum factor numerator denominator k := by
  induction m with
  | zero => rw [Nat.le_zero.mp hkm]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | heq
    · rw [partialSum, ih (Nat.le_of_lt_succ hlt), accum_eq_zero_of_le h (Nat.le_of_lt_succ hlt), Nat.add_zero]
    · rw [heq]

/-- From step `k + 1`, `fuel` more steps of the loop give the sum of the first `k + fuel` accumulators.

The loop stops early only at an accumulator of 0, and from there on the sum does not grow. -/
theorem fakeExponentialLoop_eq (factor numerator denominator fuel k : Nat) :
    fakeExponentialLoop numerator denominator fuel (k + 1) (accum factor numerator denominator k)
        (partialSum factor numerator denominator k)
      = partialSum factor numerator denominator (k + fuel) := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    by_cases hk : accum factor numerator denominator k = 0
    · -- The accumulator is already 0: the loop stops, and the sum has stopped growing.
      simp only [fakeExponentialLoop, hk, ↓reduceIte]
      exact (partialSum_eq_of_le hk (Nat.le_add_right _ _)).symm
    · -- One step of the loop is one more accumulator in the sum.
      simp only [fakeExponentialLoop, hk, ↓reduceIte]
      rw [show k + (fuel + 1) = k + 1 + fuel by omega]
      exact ih (k + 1)

/-! ## Termination -/

/-- Each step multiplies the accumulator by at most `numerator`. -/
theorem accum_succ_le (factor numerator denominator k : Nat) :
    accum factor numerator denominator (k + 1) ≤ accum factor numerator denominator k * numerator :=
  Nat.div_le_self _ _

/-- After `k` steps, the accumulator is at most `factor * denominator * numerator^k`. -/
theorem accum_le_pow (factor numerator denominator k : Nat) :
    accum factor numerator denominator k ≤ factor * denominator * numerator ^ k := by
  induction k with
  | zero => simp [accum]
  | succ k ih =>
    calc accum factor numerator denominator (k + 1)
        ≤ accum factor numerator denominator k * numerator := accum_succ_le _ _ _ _
      _ ≤ factor * denominator * numerator ^ k * numerator := Nat.mul_le_mul_right _ ih
      _ = factor * denominator * numerator ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- From step `2 * numerator` on, each step at least halves the accumulator.

For a positive denominator, the divisor `denominator * (k + 1)` is then at least twice the numerator.

A denominator of 0 makes the next accumulator 0. -/
theorem accum_succ_le_half {factor numerator denominator k : Nat} (hk : 2 * numerator ≤ k) :
    accum factor numerator denominator (k + 1) ≤ accum factor numerator denominator k / 2 := by
  rcases Nat.eq_zero_or_pos numerator with hn | hn
  · -- A numerator of 0 makes the next accumulator 0.
    simp [accum, hn]
  rcases Nat.eq_zero_or_pos denominator with hd | hd
  · -- So does a denominator of 0, since `x / 0 = 0`.
    simp [accum, hd]
  show accum factor numerator denominator k * numerator / (denominator * (k + 1))
    ≤ accum factor numerator denominator k / 2
  calc accum factor numerator denominator k * numerator / (denominator * (k + 1))
      ≤ accum factor numerator denominator k * numerator / (2 * numerator) := by
        apply Nat.div_le_div_left _ (by omega)
        calc 2 * numerator ≤ k + 1 := by omega
          _ ≤ denominator * (k + 1) := Nat.le_mul_of_pos_left _ hd
    _ = accum factor numerator denominator k / 2 := Nat.mul_div_mul_right _ _ hn

/-- After `2 * numerator + j` steps, the accumulator has been halved at least `j` times. -/
theorem accum_add_le (factor numerator denominator j : Nat) :
    accum factor numerator denominator (2 * numerator + j)
      ≤ accum factor numerator denominator (2 * numerator) / 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc accum factor numerator denominator (2 * numerator + (j + 1))
        = accum factor numerator denominator (2 * numerator + j + 1) := rfl
      _ ≤ accum factor numerator denominator (2 * numerator + j) / 2 := accum_succ_le_half (Nat.le_add_right _ _)
      _ ≤ accum factor numerator denominator (2 * numerator) / 2 ^ j / 2 := Nat.div_le_div_right ih
      _ = accum factor numerator denominator (2 * numerator) / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- `a * n^(2 * n) < 2^(a + 2 * n * n)`, since `a < 2^a` and `n < 2^n`. -/
private theorem mul_pow_lt_two_pow (a n : Nat) : a * n ^ (2 * n) < 2 ^ (a + 2 * n * n) := by
  have hpow : n ^ (2 * n) ≤ 2 ^ (2 * n * n) := by
    calc n ^ (2 * n) ≤ (2 ^ n) ^ (2 * n) := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = 2 ^ (2 * n * n) := by rw [← Nat.pow_mul, Nat.mul_comm n (2 * n)]
  calc a * n ^ (2 * n) ≤ a * 2 ^ (2 * n * n) := Nat.mul_le_mul_left _ hpow
    _ < 2 ^ a * 2 ^ (2 * n * n) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2 ^ (a + 2 * n * n) := (Nat.pow_add _ _ _).symm

/-- The loop of `fake_exponential` terminates: from step `fakeExponentialFuel - 1` on, the accumulator is 0.

So the loop stops on its own before the bound runs out. -/
theorem accum_eq_zero_of_fuel_le {factor numerator denominator k : Nat}
    (h : fakeExponentialFuel factor numerator denominator ≤ k + 1) : accum factor numerator denominator k = 0 := by
  -- Let `j = factor * denominator + 2 * numerator^2`: at step `2 * numerator + j` the accumulator is 0.
  have hzero : accum factor numerator denominator
      (2 * numerator + (factor * denominator + 2 * numerator * numerator)) = 0 := by
    -- From step `2 * numerator`, the next `j` steps divide the accumulator by at least `2^j`.
    have hle := accum_add_le factor numerator denominator (factor * denominator + 2 * numerator * numerator)
    -- The accumulator of step `2 * numerator` is below `2^j`, so the quotient is 0.
    have hlt := Nat.lt_of_le_of_lt (accum_le_pow factor numerator denominator (2 * numerator))
      (mul_pow_lt_two_pow (factor * denominator) numerator)
    rw [Nat.div_eq_of_lt hlt] at hle
    exact Nat.le_zero.mp hle
  -- Step `k` comes no earlier, and an accumulator of 0 stays 0.
  exact accum_eq_zero_of_le hzero (by unfold fakeExponentialFuel at h; omega)

/-! ## The value -/

/-- The loop of `fake_exponential`, run for `fuel` steps, gives the sum of the first `fuel` accumulators. -/
theorem fakeExponentialLoop_eq_partialSum (factor numerator denominator fuel : Nat) :
    fakeExponentialLoop numerator denominator fuel 1 (factor * denominator) 0
      = partialSum factor numerator denominator fuel := by
  have hloop := fakeExponentialLoop_eq factor numerator denominator fuel 0
  rw [Nat.zero_add fuel] at hloop
  exact hloop

/-- `fake_exponential` is the sum of the accumulators, divided by the denominator.

Any `m` at which the accumulator is 0 gives the whole sum. -/
theorem fakeExponential_eq_partialSum {factor numerator denominator m : Nat} {hd : 0 < denominator}
    (h : accum factor numerator denominator m = 0) :
    fakeExponential factor numerator denominator hd =
      partialSum factor numerator denominator m / denominator := by
  have hfuel : accum factor numerator denominator (fakeExponentialFuel factor numerator denominator) = 0 :=
    accum_eq_zero_of_fuel_le (by omega)
  unfold fakeExponential
  rw [fakeExponentialLoop_eq_partialSum]
  -- The sum has stopped growing both at the bound and at `m`, so the two sums are equal.
  rcases Nat.le_total m (fakeExponentialFuel factor numerator denominator) with hle | hle
  · rw [partialSum_eq_of_le h hle]
  · rw [partialSum_eq_of_le hfuel hle]

/-- At least `fakeExponentialFuel` steps give the same result: the bound never changes `fake_exponential`. -/
theorem fakeExponential_eq_loop {factor numerator denominator fuel : Nat} {hd : 0 < denominator}
    (h : fakeExponentialFuel factor numerator denominator ≤ fuel) :
    fakeExponential factor numerator denominator hd
      = fakeExponentialLoop numerator denominator fuel 1 (factor * denominator) 0 / denominator := by
  have hacc : accum factor numerator denominator fuel = 0 := accum_eq_zero_of_fuel_le (by omega)
  rw [fakeExponential_eq_partialSum hacc, fakeExponentialLoop_eq_partialSum]

/-- For a positive denominator, a numerator of 0 makes `fake_exponential` return its factor. -/
theorem fakeExponential_zero (factor : Nat) {denominator : Nat} (hd : 0 < denominator) :
    fakeExponential factor 0 denominator hd = factor := by
  -- The accumulators are `factor * denominator`, then 0.
  rw [fakeExponential_eq_partialSum (m := 1) (by simp [accum])]
  simp [partialSum, accum, Nat.mul_div_cancel _ hd]

/-! ## Monotonicity -/

/-- A larger numerator never lowers an accumulator. -/
theorem accum_mono {factor numerator numerator' denominator : Nat} (h : numerator ≤ numerator') (k : Nat) :
    accum factor numerator denominator k ≤ accum factor numerator' denominator k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.div_le_div_right (Nat.mul_le_mul ih h)

/-- A larger numerator never lowers the sum of the first `k` accumulators. -/
theorem partialSum_mono {factor numerator numerator' denominator : Nat} (h : numerator ≤ numerator') (k : Nat) :
    partialSum factor numerator denominator k ≤ partialSum factor numerator' denominator k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (accum_mono h k)

/-- A partial sum is at most each later one. -/
theorem partialSum_le_of_le {factor numerator denominator j k : Nat} (h : j ≤ k) :
    partialSum factor numerator denominator j ≤ partialSum factor numerator denominator k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ h)) (Nat.le_add_right _ _)
    · rw [h]; exact Nat.le_refl _

/-- `fake_exponential` is monotone in its numerator.

Both values are sums up to the later of the two bounds, and each term grows with the numerator. -/
theorem fakeExponential_mono {factor numerator numerator' denominator : Nat} {hd : 0 < denominator}
    (h : numerator ≤ numerator') :
    fakeExponential factor numerator denominator hd ≤
      fakeExponential factor numerator' denominator hd := by
  -- At the later of the two bounds, both accumulators are 0.
  have h1 : fakeExponentialFuel factor numerator denominator
      ≤ max (fakeExponentialFuel factor numerator denominator) (fakeExponentialFuel factor numerator' denominator) + 1 :=
    Nat.le_succ_of_le (Nat.le_max_left _ _)
  have h2 : fakeExponentialFuel factor numerator' denominator
      ≤ max (fakeExponentialFuel factor numerator denominator) (fakeExponentialFuel factor numerator' denominator) + 1 :=
    Nat.le_succ_of_le (Nat.le_max_right _ _)
  rw [fakeExponential_eq_partialSum (accum_eq_zero_of_fuel_le h1),
    fakeExponential_eq_partialSum (accum_eq_zero_of_fuel_le h2)]
  exact Nat.div_le_div_right (partialSum_mono h _)

/-! ## The base fee per blob gas -/

/-- The base fee per blob gas is monotone in the excess blob gas. -/
theorem getBaseFeePerBlobGas_mono (blobSchedule : BlobSchedule)
    {excessBlobGas excessBlobGas' : Nat} (h : excessBlobGas ≤ excessBlobGas') :
    getBaseFeePerBlobGas blobSchedule excessBlobGas ≤
      getBaseFeePerBlobGas blobSchedule excessBlobGas' :=
  fakeExponential_mono h

/-- With an excess of 0, the base fee per blob gas is `MIN_BASE_FEE_PER_BLOB_GAS`. -/
theorem getBaseFeePerBlobGas_zero (blobSchedule : BlobSchedule) :
    getBaseFeePerBlobGas blobSchedule 0 = MIN_BASE_FEE_PER_BLOB_GAS :=
  fakeExponential_zero _ blobSchedule.baseFeeUpdateFraction_pos

/-- The base fee per blob gas is never below `MIN_BASE_FEE_PER_BLOB_GAS`. -/
theorem le_getBaseFeePerBlobGas (blobSchedule : BlobSchedule) (excessBlobGas : Nat) :
    MIN_BASE_FEE_PER_BLOB_GAS ≤ getBaseFeePerBlobGas blobSchedule excessBlobGas := by
  rw [← getBaseFeePerBlobGas_zero blobSchedule]
  exact getBaseFeePerBlobGas_mono blobSchedule (Nat.zero_le _)

/-- At `n` update fractions of excess, the blob base fee is at least `1 + n`. -/
theorem le_getBaseFeePerBlobGas_mul (blobSchedule : BlobSchedule) (n : Nat) :
    -- The fee grows by at least one wei per update fraction of excess.
    1 + n ≤ getBaseFeePerBlobGas blobSchedule (blobSchedule.baseFeeUpdateFraction * n) := by
  have hd : 0 < blobSchedule.baseFeeUpdateFraction := blobSchedule.baseFeeUpdateFraction_pos
  have h2 : partialSum 1 (blobSchedule.baseFeeUpdateFraction * n)
        blobSchedule.baseFeeUpdateFraction 2 =
      blobSchedule.baseFeeUpdateFraction + blobSchedule.baseFeeUpdateFraction * n := by
    simp only [partialSum, accum, Nat.one_mul, Nat.mul_one, Nat.zero_add]
    rw [Nat.mul_comm blobSchedule.baseFeeUpdateFraction (blobSchedule.baseFeeUpdateFraction * n),
      Nat.mul_div_cancel _ hd]
  have hsum : blobSchedule.baseFeeUpdateFraction + blobSchedule.baseFeeUpdateFraction * n ≤
      partialSum 1 (blobSchedule.baseFeeUpdateFraction * n) blobSchedule.baseFeeUpdateFraction
        (fakeExponentialFuel 1 (blobSchedule.baseFeeUpdateFraction * n)
          blobSchedule.baseFeeUpdateFraction) := by
    rw [← h2]
    exact partialSum_le_of_le (by unfold fakeExponentialFuel; omega)
  have hacc : accum 1 (blobSchedule.baseFeeUpdateFraction * n) blobSchedule.baseFeeUpdateFraction
      (fakeExponentialFuel 1 (blobSchedule.baseFeeUpdateFraction * n)
        blobSchedule.baseFeeUpdateFraction) = 0 :=
    accum_eq_zero_of_fuel_le (by omega)
  have hfe : getBaseFeePerBlobGas blobSchedule (blobSchedule.baseFeeUpdateFraction * n) =
      partialSum 1 (blobSchedule.baseFeeUpdateFraction * n) blobSchedule.baseFeeUpdateFraction
        (fakeExponentialFuel 1 (blobSchedule.baseFeeUpdateFraction * n)
          blobSchedule.baseFeeUpdateFraction) / blobSchedule.baseFeeUpdateFraction := by
    unfold getBaseFeePerBlobGas MIN_BASE_FEE_PER_BLOB_GAS
    exact fakeExponential_eq_partialSum hacc
  rw [hfe]
  apply (Nat.le_div_iff_mul_le hd).mpr
  calc (1 + n) * blobSchedule.baseFeeUpdateFraction
      = blobSchedule.baseFeeUpdateFraction + blobSchedule.baseFeeUpdateFraction * n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n blobSchedule.baseFeeUpdateFraction]
    _ ≤ _ := hsum

/-! ## The fee within 256 bits -/

/-- An excess at which the fee first reaches a bound splits every excess in two.

The fee is below the bound exactly below that excess, since it is monotone. -/
theorem getBaseFeePerBlobGas_lt_iff_of_threshold {blobSchedule : BlobSchedule}
    {bound threshold : Nat} (below : getBaseFeePerBlobGas blobSchedule (threshold - 1) < bound)
    (reach : bound ≤ getBaseFeePerBlobGas blobSchedule threshold) (excessBlobGas : Nat) :
    getBaseFeePerBlobGas blobSchedule excessBlobGas < bound ↔ excessBlobGas < threshold := by
  constructor
  · -- From the threshold up, the fee is at least its value there.
    intro h
    refine Nat.lt_of_not_le fun hle => ?_
    have := getBaseFeePerBlobGas_mono blobSchedule hle
    omega
  · -- Below the threshold, the fee is at most its value one step below.
    intro h
    exact Nat.lt_of_le_of_lt (getBaseFeePerBlobGas_mono blobSchedule (by omega)) below

/-- The least excess blob gas at which the mainnet fee of a fork reaches `2^256`, from Dencun.

Each value is about 177.4457 times the update fraction, since `ln 2^256` is about 177.4457.

From that excess on, BLOBBASEFEE aborts the execution, since no word holds the fee. -/
def blobBaseFeeOverflowExcess (fork : Fork) : Since .dencun fork Nat := fun _ =>
  if fork ≥ .bpo2 then 2073394371
  else if fork ≥ .bpo1 then 1480995878
  else if fork ≥ .pectra then 888597562
  else 592398316

/-- Under the mainnet blob schedule of a fork, the fee is below `2^256` exactly below its threshold.

So the threshold is exact: the fee one excess below it fits in 256 bits, and its own does not. -/
theorem getBaseFeePerBlobGas_blobSchedule_lt_iff {fork : Fork} (h : .dencun ≤ fork)
    (excessBlobGas : Nat) :
    getBaseFeePerBlobGas (blobSchedule fork h) excessBlobGas < 2 ^ 256 ↔
      excessBlobGas < blobBaseFeeOverflowExcess fork h := by
  -- The kernel evaluates the fee on both sides of each threshold, in about 500 steps of the loop.
  have key (blobSchedule : BlobSchedule) (threshold : Nat)
      (below : getBaseFeePerBlobGas blobSchedule (threshold - 1) < 2 ^ 256)
      (reach : 2 ^ 256 ≤ getBaseFeePerBlobGas blobSchedule threshold) :=
    getBaseFeePerBlobGas_lt_iff_of_threshold below reach excessBlobGas
  unfold blobSchedule blobBaseFeeOverflowExcess
  by_cases h2 : fork ≥ .bpo2
  · simp only [h2, ↓reduceIte]
    exact key _ _ (by decide +kernel) (by decide +kernel)
  by_cases h1 : fork ≥ .bpo1
  · simp only [h2, h1, ↓reduceIte]
    exact key _ _ (by decide +kernel) (by decide +kernel)
  by_cases hp : fork ≥ .pectra
  · simp only [h2, h1, hp, ↓reduceIte]
    exact key _ _ (by decide +kernel) (by decide +kernel)
  simp only [h2, h1, hp, ↓reduceIte]
  exact key _ _ (by decide +kernel) (by decide +kernel)

/-! ## The excess blob gas -/

/-- The reserve condition of EIP-7918: a blob costs less than `BLOB_BASE_COST` execution gas. -/
abbrev BelowReserve (blobSchedule : BlobSchedule) (parentExcessBlobGas parentBaseFeePerGas : Nat) :
    Prop :=
  BLOB_BASE_COST * parentBaseFeePerGas >
    GAS_PER_BLOB * getBaseFeePerBlobGas blobSchedule parentExcessBlobGas

/-- The reserve condition holds iff 16 times the blob base fee is below the execution base fee. -/
theorem belowReserve_iff (blobSchedule : BlobSchedule)
    (parentExcessBlobGas parentBaseFeePerGas : Nat) :
    -- The EIP-7918 reserve condition holds.
    BelowReserve blobSchedule parentExcessBlobGas parentBaseFeePerGas ↔
      -- Sixteen times the blob base fee is below the parent execution base fee.
      16 * getBaseFeePerBlobGas blobSchedule parentExcessBlobGas < parentBaseFeePerGas := by
  unfold BelowReserve BLOB_BASE_COST GAS_PER_BLOB
  omega

/-- Lowering the parent excess blob gas preserves the EIP-7918 reserve condition. -/
theorem belowReserve_of_le {blobSchedule : BlobSchedule} {excess excess' parentBaseFeePerGas : Nat}
    -- The first excess is at most the second.
    (le : excess ≤ excess')
    -- The reserve condition holds at the larger excess.
    (below : BelowReserve blobSchedule excess' parentBaseFeePerGas) :
    -- The reserve condition holds at the smaller excess.
    BelowReserve blobSchedule excess parentBaseFeePerGas := by
  have mono := getBaseFeePerBlobGas_mono blobSchedule le
  rw [belowReserve_iff] at below ⊢
  omega

/-- Downward induction from an excess that escapes the reserve finds the least such excess. -/
private theorem exists_least_not_belowReserve (blobSchedule : BlobSchedule)
    (parentBaseFeePerGas : Nat) :
    ∀ n, ¬ BelowReserve blobSchedule n parentBaseFeePerGas →
      ∃ threshold ≤ n, ¬ BelowReserve blobSchedule threshold parentBaseFeePerGas ∧
        ∀ excess < threshold, BelowReserve blobSchedule excess parentBaseFeePerGas
  | 0, notBelow => ⟨0, Nat.le_refl 0, notBelow, fun _ h => by omega⟩
  | n + 1, notBelow => by
    by_cases below : BelowReserve blobSchedule n parentBaseFeePerGas
    · exact ⟨n + 1, Nat.le_refl _, notBelow, fun excess lt =>
        belowReserve_of_le (by omega) below⟩
    · obtain ⟨threshold, le, notBelowT, belowLt⟩ :=
        exists_least_not_belowReserve blobSchedule parentBaseFeePerGas n below
      exact ⟨threshold, Nat.le_succ_of_le le, notBelowT, belowLt⟩

/-- Every blob schedule and base fee have an excess threshold below which the reserve binds. -/
theorem exists_belowReserve_threshold (blobSchedule : BlobSchedule) (parentBaseFeePerGas : Nat) :
    -- There is a threshold at most `baseFeeUpdateFraction * parentBaseFeePerGas`.
    ∃ threshold ≤ blobSchedule.baseFeeUpdateFraction * parentBaseFeePerGas,
      -- The reserve condition holds iff the parent excess is below that threshold.
      ∀ excess, BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < threshold := by
  have escape : ¬ BelowReserve blobSchedule
      (blobSchedule.baseFeeUpdateFraction * parentBaseFeePerGas) parentBaseFeePerGas := by
    have fee := le_getBaseFeePerBlobGas_mul blobSchedule parentBaseFeePerGas
    rw [belowReserve_iff]
    omega
  obtain ⟨threshold, le, notBelow, belowLt⟩ :=
    exists_least_not_belowReserve blobSchedule parentBaseFeePerGas
      (blobSchedule.baseFeeUpdateFraction * parentBaseFeePerGas) escape
  refine ⟨threshold, le, fun excess => ⟨fun below => ?_, belowLt excess⟩⟩
  refine Nat.lt_of_not_le fun ge => ?_
  exact notBelow (belowReserve_of_le ge below)

/-- The excess threshold of the EIP-7918 reserve condition is unique. -/
theorem belowReserve_threshold_unique {blobSchedule : BlobSchedule}
    {parentBaseFeePerGas first second : Nat}
    -- The first threshold characterizes the reserve condition.
    (firstIff : ∀ excess, BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < first)
    -- The second threshold characterizes the reserve condition.
    (secondIff : ∀ excess, BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < second) :
    -- The two thresholds are equal.
    first = second := by
  have h1 : ¬ first < second := fun lt =>
    Nat.lt_irrefl first ((firstIff first).mp ((secondIff first).mpr lt))
  have h2 : ¬ second < first := fun lt =>
    Nat.lt_irrefl second ((secondIff second).mp ((firstIff second).mpr lt))
  omega

/-- The reserve excess threshold is zero iff the parent execution base fee is at most 16 wei. -/
theorem belowReserve_threshold_eq_zero_iff {blobSchedule : BlobSchedule}
    {parentBaseFeePerGas threshold : Nat}
    -- The threshold characterizes the reserve condition.
    (iff : ∀ excess, BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < threshold) :
    -- The threshold is zero iff the parent execution base fee is at most 16 wei.
    threshold = 0 ↔ parentBaseFeePerGas ≤ 16 := by
  have zeroFee : getBaseFeePerBlobGas blobSchedule 0 = 1 := getBaseFeePerBlobGas_zero blobSchedule
  have zeroIff := iff 0
  rw [belowReserve_iff, zeroFee] at zeroIff
  omega

variable {fork : Fork} {blobSchedule : BlobSchedule}

/-- Below the target, the excess is 0 at every fork, whatever the reserve price. -/
theorem calcExcessBlobGas_of_lt {parentExcessBlobGas parentBlobGasUsed : Nat}
    (parentBaseFeePerGas : Nat)
    (h : parentExcessBlobGas + parentBlobGasUsed < GAS_PER_BLOB * blobSchedule.target.toNat) :
    calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas
      = 0 := by
  simp only [calcExcessBlobGas, h, ↓reduceIte]

/-- Without the reserve price, the excess is the parent's excess and blob gas, minus the target.

It is at least 0.

That is the rule before Fusaka, and the rule from Fusaka at or above the reserve price. -/
theorem calcExcessBlobGas_eq_sub {parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas : Nat}
    (h : ¬(fork ≥ .fusaka ∧ BelowReserve blobSchedule parentExcessBlobGas parentBaseFeePerGas)) :
    calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas
      = parentExcessBlobGas + parentBlobGasUsed - GAS_PER_BLOB * blobSchedule.target.toNat := by
  unfold BelowReserve at h
  simp only [calcExcessBlobGas, h, ↓reduceIte]
  -- Below the target both sides are 0, and from the target up they are the same subtraction.
  split <;> omega

/-- Before Fusaka, the excess is the parent's excess plus its blob gas, minus the target. -/
theorem calcExcessBlobGas_of_lt_fusaka
    {parentExcessBlobGas parentBlobGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (hFork : fork < .fusaka) :
    calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas
      = parentExcessBlobGas + parentBlobGasUsed - GAS_PER_BLOB * blobSchedule.target.toNat :=
  calcExcessBlobGas_eq_sub fun h => absurd h.1 (Nat.not_le_of_lt hFork)

/-- From Fusaka, below the reserve price and from the target, the excess grows more slowly. -/
theorem calcExcessBlobGas_of_below
    -- These are the parent's excess blob gas, blob gas used and base fee.
    {parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas : Nat}
    -- The fork is Fusaka or later.
    (hFork : fork ≥ .fusaka)
    -- The parent's excess plus its blob gas used is at least the target blob gas.
    (ht : GAS_PER_BLOB * blobSchedule.target.toNat ≤ parentExcessBlobGas + parentBlobGasUsed)
    -- A blob costs less than the reserve price of EIP-7918, at the parent's base fee.
    (h : BelowReserve blobSchedule parentExcessBlobGas parentBaseFeePerGas) :
    -- The excess is the parent's excess plus `parentBlobGasUsed * (max - target) / max`.
    calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas
      = parentExcessBlobGas +
        parentBlobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
          blobSchedule.max.toNat := by
  unfold BelowReserve at h
  simp only [calcExcessBlobGas, Nat.not_lt.mpr ht, hFork, h, and_self, ↓reduceIte]

/-- From Fusaka, below the reserve price and at the target or above, the excess does not fall. -/
theorem le_calcExcessBlobGas_of_below
    {parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas : Nat} (hFork : fork ≥ .fusaka)
    (ht : GAS_PER_BLOB * blobSchedule.target.toNat ≤ parentExcessBlobGas + parentBlobGasUsed)
    (h : BelowReserve blobSchedule parentExcessBlobGas parentBaseFeePerGas) :
    parentExcessBlobGas ≤
      calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed
        parentBaseFeePerGas := by
  rw [calcExcessBlobGas_of_below hFork ht h]
  exact Nat.le_add_right _ _

/-- A parent within its maximum raises the excess by at most `GAS_PER_BLOB * (max - target)`. -/
theorem calcExcessBlobGas_le (parentExcessBlobGas parentBaseFeePerGas : Nat)
    {parentBlobGasUsed : Nat} (h : parentBlobGasUsed ≤ GAS_PER_BLOB * blobSchedule.max.toNat) :
    calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas
      ≤ parentExcessBlobGas +
        GAS_PER_BLOB * (blobSchedule.max.toNat - blobSchedule.target.toNat) := by
  by_cases hReserve :
      fork ≥ .fusaka ∧ BelowReserve blobSchedule parentExcessBlobGas parentBaseFeePerGas
  · rcases Nat.lt_or_ge (parentExcessBlobGas + parentBlobGasUsed)
        (GAS_PER_BLOB * blobSchedule.target.toNat) with hlt | hge
    · rw [calcExcessBlobGas_of_lt _ hlt]
      exact Nat.zero_le _
    · rw [calcExcessBlobGas_of_below hReserve.1 hge hReserve.2]
      apply Nat.add_le_add_left
      -- The parent's blob gas is at most `GAS_PER_BLOB * max`, and the `max` cancels.
      calc parentBlobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
            blobSchedule.max.toNat
          ≤ GAS_PER_BLOB * blobSchedule.max.toNat *
                (blobSchedule.max.toNat - blobSchedule.target.toNat) /
              blobSchedule.max.toNat :=
            Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
        _ = GAS_PER_BLOB * (blobSchedule.max.toNat - blobSchedule.target.toNat) := by
            rw [Nat.mul_right_comm,
              Nat.mul_div_cancel _ (UInt64.lt_iff_toNat_lt.mp blobSchedule.max_pos)]
  · -- `GAS_PER_BLOB * (max - target)` is `GAS_PER_BLOB * max - GAS_PER_BLOB * target`.
    rw [calcExcessBlobGas_eq_sub hReserve, Nat.mul_sub]
    omega

/-- Under every blob schedule, more blob gas in the parent never lowers the excess.

The reserve condition reads the parent's excess and base fee, not its blob gas. -/
theorem calcExcessBlobGas_mono_used (parentExcessBlobGas parentBaseFeePerGas : Nat)
    {parentBlobGasUsed parentBlobGasUsed' : Nat} (h : parentBlobGasUsed ≤ parentBlobGasUsed') :
    calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas
      ≤ calcExcessBlobGas fork blobSchedule parentExcessBlobGas parentBlobGasUsed'
        parentBaseFeePerGas := by
  by_cases hReserve :
      fork ≥ .fusaka ∧ BelowReserve blobSchedule parentExcessBlobGas parentBaseFeePerGas
  · rcases Nat.lt_or_ge (parentExcessBlobGas + parentBlobGasUsed)
        (GAS_PER_BLOB * blobSchedule.target.toNat) with hlt | hge
    · rw [calcExcessBlobGas_of_lt _ hlt]
      exact Nat.zero_le _
    · rw [calcExcessBlobGas_of_below hReserve.1 hge hReserve.2,
        calcExcessBlobGas_of_below hReserve.1 (by omega) hReserve.2]
      exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)) _
  · rw [calcExcessBlobGas_eq_sub hReserve, calcExcessBlobGas_eq_sub hReserve]
    omega

/-! ## The blob schedule of a chain

A chain with no blob schedule of its own, as mainnet, Hoodi and Sepolia, has those of the forks.
-/

/-- A chain that sets no blob schedule at a block gives the block the blob schedule of its fork. -/
theorem chainBlobSchedule_of_none {config : ChainConfig} {number timestamp : Nat}
    (h : config.blobScheduleAt number timestamp = none) :
    chainBlobSchedule config fork number timestamp = BlobBaseFee.blobSchedule fork := by
  funext hDencun
  simp [chainBlobSchedule, h]

/-- A blob schedule that a chain sets at a block replaces the blob schedule of the fork. -/
theorem chainBlobSchedule_of_some {config : ChainConfig} {number timestamp : Nat}
    (h : config.blobScheduleAt number timestamp = some blobSchedule) (hDencun : .dencun ≤ fork) :
    chainBlobSchedule config fork number timestamp hDencun = blobSchedule := by
  simp [chainBlobSchedule, h]

/-- Every block of mainnet has the blob schedule of its fork. -/
theorem chainBlobSchedule_mainnet (number timestamp : Nat) :
    chainBlobSchedule ChainConfig.mainnet fork number timestamp = BlobBaseFee.blobSchedule fork :=
  chainBlobSchedule_of_none (ChainConfig.mainnet_blobScheduleAt number timestamp)

/-- Every block of Hoodi has the blob schedule of its fork. -/
theorem chainBlobSchedule_hoodi (number timestamp : Nat) :
    chainBlobSchedule ChainConfig.hoodi fork number timestamp = BlobBaseFee.blobSchedule fork :=
  chainBlobSchedule_of_none (ChainConfig.hoodi_blobScheduleAt number timestamp)

/-- Every block of Sepolia has the blob schedule of its fork. -/
theorem chainBlobSchedule_sepolia (number timestamp : Nat) :
    chainBlobSchedule ChainConfig.sepolia fork number timestamp = BlobBaseFee.blobSchedule fork :=
  chainBlobSchedule_of_none (ChainConfig.sepolia_blobScheduleAt number timestamp)

end EthLib.Execution.Fees.BlobBaseFee
