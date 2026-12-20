module

public import EthLib.Base.ChainConfig.Basic

/-!
# `Fees.BlobBaseFee`

The base fee per blob gas and the excess blob gas: the blob gas rules of [EIP-4844][eip-4844].

From Fusaka, the excess also follows the reserve price of [EIP-7918][eip-7918].

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#functions
-/

@[expose] public section

namespace EthLib.Execution.Fees.BlobBaseFee

open EthLib.Base

/-- `MIN_BASE_FEE_PER_BLOB_GAS` of [EIP-4844][eip-4844]: the blob base fee at an excess of 0.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters -/
def MIN_BASE_FEE_PER_BLOB_GAS : Nat := 1

/-- `BLOB_BASE_COST` of [EIP-7918][eip-7918]: the execution gas whose price is the reserve price.

[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#parameters -/
def BLOB_BASE_COST : Nat := 2 ^ 13

/-- The loop of `fake_exponential` in [EIP-4844][eip-4844], run for at most `fuel` steps.

Step `i` holds the term `a_(i-1)` and the sum `a_0 + ... + a_(i-2)` of the terms before it.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#helpers -/
def fakeExponentialLoop (numerator denominator fuel i numeratorAccum output : Nat) : Nat :=
  -- The terms can grow at first, so the recursion counts down `fuel` instead.
  match fuel with
  -- Out of fuel: the sum so far, never reached with the fuel of the fake exponential.
  | 0 => output
  -- Step `i`, with the term `a_(i-1)` and the sum `a_0 + ... + a_(i-2)`.
  | fuel + 1 =>
    -- `a_(i-1) = 0`: every later term is 0 too, so the sum is final.
    if numeratorAccum = 0 then
      output
    else
      fakeExponentialLoop numerator denominator fuel
        -- Step `i + 1`.
        (i + 1)
        -- `a_i = floor(a_(i-1) * n / (d * i))`, for the numerator `n` and the denominator `d`.
        (numeratorAccum * numerator / (denominator * i))
        -- `a_0 + ... + a_(i-1)`.
        (output + numeratorAccum)

/-- An upper bound on the steps that the loop of the fake exponential takes to meet a zero term.

The terms can grow at first, so the bound waits until each step at least halves the term.

At `d = 0`, the first term `f * d` is already 0. -/
def fakeExponentialFuel (factor numerator denominator : Nat) : Nat :=
  -- Phase 1, `2n` steps: for `k >= 2n` and `d > 0`, `d * (k + 1) > 2n`, so `a_(k+1) <= a_k / 2`.
  2 * numerator
    -- Phase 2: `a_(2n) <= f * d * n^(2n) < 2^(f * d + 2n^2)`, and that many halvings give 0.
    + (factor * denominator + 2 * numerator * numerator)
    -- Phase 3: one more step reads the zero term and stops.
    + 1

/-- `fake_exponential` of [EIP-4844][eip-4844]: `factor * e^(numerator / denominator)` in integers.

For `f = factor`, `d = denominator` and the rational `x = numerator / d`, it is `floor(S / d)`.

`S` sums the terms `a_k`: the Taylor terms `f * d * x^k / k!` of `f * d * e^x`, rounded down.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#helpers -/
def fakeExponential (factor numerator denominator : Nat) (_hd : 0 < denominator) : Nat :=
  -- `S`, with enough fuel to reach a zero term, where the loop of the EIP stops.
  let output :=
    fakeExponentialLoop numerator denominator (fakeExponentialFuel factor numerator denominator)
      -- Step 1.
      1
      -- `a_0 = f * d`, scaled by `d` so that each rounding loses less.
      (factor * denominator)
      -- The empty sum.
      0
  -- `floor(S / d)`, with `d > 0`, so Lean's `y / 0 = 0` never applies.
  output / denominator

/-- `get_base_fee_per_blob_gas` of [EIP-4844][eip-4844]: the base fee per blob gas at an excess.

It is about `MIN_BASE_FEE_PER_BLOB_GAS * e^(x / F)`, for the excess `x` and the update fraction `F`.

`F` is `BLOB_BASE_FEE_UPDATE_FRACTION`, set by each fork and by a chain ([EIP-7892][eip-7892]).

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-base-fee-computations -/
def getBaseFeePerBlobGas (blobSchedule : BlobSchedule) (excessBlobGas : Nat) : Nat :=
  -- The fake exponential of the minimum fee, `x` and `F`.
  fakeExponential MIN_BASE_FEE_PER_BLOB_GAS excessBlobGas blobSchedule.baseFeeUpdateFraction
    blobSchedule.baseFeeUpdateFraction_pos

/-- The mainnet blob schedule of a fork, from Dencun on.

A chain configuration can set others, as [EIP-7892][eip-7892] allows.

[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-schedule-configuration -/
def blobSchedule (fork : Fork) : Since .dencun fork BlobSchedule := fun _ =>
  -- From BPO2 on: [EIP-8135][eip-8135], since no EIP sets the values of a later fork.
  --
  -- [eip-8135]: https://eips.ethereum.org/EIPS/eip-8135#bpo2-parameters
  if fork ≥ .bpo2 then { target := 14, max := 21, baseFeeUpdateFraction := 11684671 }
  -- At BPO1: [EIP-8134][eip-8134].
  --
  -- [eip-8134]: https://eips.ethereum.org/EIPS/eip-8134#bpo1-parameters
  else if fork ≥ .bpo1 then { target := 10, max := 15, baseFeeUpdateFraction := 8346193 }
  -- At Pectra and Fusaka: [EIP-7691][eip-7691], which Fusaka keeps.
  --
  -- [eip-7691]: https://eips.ethereum.org/EIPS/eip-7691#parameters
  else if fork ≥ .pectra then { target := 6, max := 9, baseFeeUpdateFraction := 5007716 }
  -- At Dencun: [EIP-4844][eip-4844], with its blob gas target and max divided by `2^17`.
  --
  -- [eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters
  else { target := 3, max := 6, baseFeeUpdateFraction := 3338477 }

/-- The blob schedule of a block on a chain from Dencun, by the activations of [EIP-7892][eip-7892].

The excess blob gas, the blob gas limit, the blob gas price and `BLOBBASEFEE` read it.

[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration -/
def chainBlobSchedule (config : ChainConfig) (fork : Fork) (number timestamp : Nat) :
    Since .dencun fork BlobSchedule := fun h =>
  -- The last blob schedule of the chain that the block has reached, else the one of the fork.
  (config.blobScheduleAt number timestamp).getD (blobSchedule fork h)

/-- `calc_excess_blob_gas` of [EIP-4844][eip-4844], and of [EIP-7918][eip-7918] from Fusaka.

It reads the parent's excess `e`, blob gas used `u` and base fee `f`, with `e = u = 0` pre-Dencun.

The header stores the result in 64 bits, so `2^64` or more makes the header invalid.

With mainnet blob schedules and `u` within its limit, the result exceeds `e` by less than `2^20`.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#header-extension
[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#functions -/
def calcExcessBlobGas (fork : Fork) (blobSchedule : BlobSchedule)
    (parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas : Nat) : Nat :=
  -- `T = GAS_PER_BLOB * target`, from the blob schedule of this block, as EIP-7918 asks.
  let targetBlobGas := GAS_PER_BLOB * blobSchedule.target.toNat
  -- `e + u < T`: the excess is 0, while for a large `e` the sum can pass `2^64` (SOUNDNESS.md).
  if parentExcessBlobGas + parentBlobGasUsed < targetBlobGas then
    0
  -- From Fusaka, `BLOB_BASE_COST * f > GAS_PER_BLOB * b`, for `b` the blob base fee at `e`.
  --
  -- `b` uses the update fraction of this block, as EIP-7918 asks.
  else if fork ≥ .fusaka ∧ BLOB_BASE_COST * parentBaseFeePerGas >
      GAS_PER_BLOB * getBaseFeePerBlobGas blobSchedule parentExcessBlobGas then
    -- `e + floor(u * (max - target) / max)`, exact since `target <= max`.
    --
    -- `u * (max - target)` can pass `2^64` (SOUNDNESS.md), while the result stays below.
    parentExcessBlobGas +
      parentBlobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
        blobSchedule.max.toNat
  else
    -- `e + u - T`, exact since `e + u >= T`.
    parentExcessBlobGas + parentBlobGasUsed - targetBlobGas

end EthLib.Execution.Fees.BlobBaseFee
