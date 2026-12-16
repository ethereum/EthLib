module

public import EthLib.Base.ChainConfig.Basic

/-!
# `Fees.BlobBaseFee`

The base fee per blob gas of EIP-4844: blobs pay in blob gas, which has a fee market of its own.

Its reserve price comes from EIP-7918.

Sources: <https://eips.ethereum.org/EIPS/eip-4844> and <https://eips.ethereum.org/EIPS/eip-7918>.
-/

@[expose] public section

namespace EthLib.Execution.Fees.BlobBaseFee

open EthLib.Base

/-- The fee at an excess of 0: `MIN_BASE_FEE_PER_BLOB_GAS` of [EIP-4844][eip-4844].

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters -/
def MIN_BASE_FEE_PER_BLOB_GAS : Nat := 1

/-- The execution gas that prices the reserve: `BLOB_BASE_COST` of [EIP-7918][eip-7918].

[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#parameters -/
def BLOB_BASE_COST : Nat := 2 ^ 13

/-- The loop of `fake_exponential` in [EIP-4844][eip-4844], run for at most `fuel` steps.

Step `i` holds the term `a_(i-1)` and the sum `a_0 + ... + a_(i-2)` of the terms before it.

For the numerator `n` and denominator `d`, the next term is `a_i = floor(a_(i-1) * n / (d * i))`.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#helpers -/
def fakeExponentialLoop (numerator denominator fuel i numeratorAccum output : Nat) : Nat :=
  -- The terms grow while `i` is below the rational `n / d`, so the recursion counts down `fuel`.
  match fuel with
  -- Out of fuel: the sum so far, never reached with the fuel of the fake exponential.
  | 0 => output
  -- Step `i`, with the term `a_(i-1)` and the sum `a_0 + ... + a_(i-2)`.
  | fuel + 1 =>
    -- A zero term ends the series, since every later term is 0 too.
    if numeratorAccum = 0 then
      output
    else
      fakeExponentialLoop numerator denominator fuel
        -- The next step.
        (i + 1)
        -- `a_i = floor(a_(i-1) * n / (d * i))`: the Taylor ratio `x / i`, for the rational `x`.
        (numeratorAccum * numerator / (denominator * i))
        -- The sum gains `a_(i-1)`.
        (output + numeratorAccum)

/-- An upper bound on the steps that the loop of the fake exponential takes to meet a zero term.

The terms can grow at first, so the bound first waits until each step at least halves the term.

The loop itself stops at its first zero term, which the bound only has to reach. -/
def fakeExponentialFuel (factor numerator denominator : Nat) : Nat :=
  -- Phase 1: after `2n` steps, each step at least halves the term.
  --
  -- For `k >= 2n` and `d > 0`, the divisor `d * (k + 1)` exceeds `2n`, so `a_(k+1) <= a_k / 2`.
  --
  -- For `d = 0`, the first term `a_0 = f * d` is already 0.
  2 * numerator
    -- Phase 2: enough halvings to bring the term to 0.
    --
    -- Each step multiplies by at most `n`, so `a_(2n) <= f * d * n^(2n) < 2^(f * d + 2n^2)`.
    --
    -- An integer below `2^m` is 0 after `m` halvings: `27 < 2^5` gives 13, 6, 3, 1, then 0.
    + (factor * denominator + 2 * numerator * numerator)
    -- Phase 3: one more step reads the zero term and stops.
    + 1

/-- `factor * e^(numerator / denominator)` in integers: `fake_exponential` of [EIP-4844][eip-4844].

For `f = factor`, `d = denominator` and the rational `x = numerator / d`, it is `floor(S / d)`.

`S` sums the terms `a_k`: the Taylor terms `f * d * x^k / k!` of `f * d * e^x`, rounded down.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#helpers -/
def fakeExponential (factor numerator denominator : Nat) (_hd : 0 < denominator) : Nat :=
  -- The sum of the terms, with enough fuel to reach a zero term, as the loop of the EIP does.
  let output :=
    fakeExponentialLoop numerator denominator (fakeExponentialFuel factor numerator denominator)
      -- Step 1.
      1
      -- `a_0 = f * d`: the term `f * x^0 / 0!`, scaled by `d` so that each rounding loses less.
      (factor * denominator)
      -- The empty sum.
      0
  -- The division by `d` removes that scale, rounding down.
  --
  -- The denominator is positive, so Lean's `x / 0 = 0` never applies.
  output / denominator

/-- The base fee per blob gas at an excess: `get_base_fee_per_blob_gas` of [EIP-4844][eip-4844].

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting -/
def getBaseFeePerBlobGas (blobSchedule : BlobSchedule) (excessBlobGas : Nat) : Nat :=
  -- It grows exponentially with the excess, as the Rationale of EIP-4844 says.
  --
  -- It approximates `MIN_BASE_FEE_PER_BLOB_GAS * e^(x / F)` in integers.
  --
  -- Here `x` is the excess, and `F` the update fraction.
  --
  -- The EIP's `BLOB_BASE_FEE_UPDATE_FRACTION` is the update fraction of the blobSchedule.
  --
  -- EIP-7691 and the BPO forks change that fraction, and EIP-7892 makes it configuration.
  fakeExponential MIN_BASE_FEE_PER_BLOB_GAS excessBlobGas blobSchedule.baseFeeUpdateFraction
    blobSchedule.baseFeeUpdateFraction_pos

/-- The mainnet blob schedule of a fork, from Dencun on.

A chain configuration can set others, as [EIP-7892][eip-7892] allows.

[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-schedule-configuration -/
def blobSchedule (fork : Fork) : Since .dencun fork BlobSchedule := fun _ =>
  -- From BPO2: the parameters of [EIP-8135][eip-8135].
  --
  -- The draft EIP-8138 names BPO3 without values, and no EIP sets BPO4, BPO5 or a later fork.
  --
  -- So every fork from BPO2 on keeps these values.
  --
  -- [eip-8135]: https://eips.ethereum.org/EIPS/eip-8135#bpo2-parameters
  if fork ≥ .bpo2 then { target := 14, max := 21, baseFeeUpdateFraction := 11684671 }
  -- At BPO1: the parameters of [EIP-8134][eip-8134].
  --
  -- [eip-8134]: https://eips.ethereum.org/EIPS/eip-8134#bpo1-parameters
  else if fork ≥ .bpo1 then { target := 10, max := 15, baseFeeUpdateFraction := 8346193 }
  -- At Pectra and Fusaka: the parameters of [EIP-7691][eip-7691].
  --
  -- Fusaka keeps the target, the max and the update fraction of Pectra.
  --
  -- [eip-7691]: https://eips.ethereum.org/EIPS/eip-7691#parameters
  else if fork ≥ .pectra then { target := 6, max := 9, baseFeeUpdateFraction := 5007716 }
  -- At Dencun: the parameters of [EIP-4844][eip-4844].
  --
  -- The EIP gives the target and the max in blob gas, so each is divided by the `2^17` of a blob.
  --
  -- [eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters
  else { target := 3, max := 6, baseFeeUpdateFraction := 3338477 }

/-- The blob schedule of a block on a chain from Dencun, by the activations of [EIP-7892][eip-7892].

The header check reads it for the excess blob gas.

The block environment reads it for the blob gas limit, the blob gas price and BLOBBASEFEE.

[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration -/
def chainBlobSchedule (config : ChainConfig) (fork : Fork) (number timestamp : Nat) :
    Since .dencun fork BlobSchedule := fun h =>
  -- The blob schedule is the last one that the chain sets itself and that the block has reached.
  --
  -- Without one, it is the blob schedule of the fork.
  (config.blobScheduleAt number timestamp).getD (blobSchedule fork h)

/-- The excess blob gas of a block, the blob gas used above the target so far, from its parent's.

It follows [EIP-7918][eip-7918] from Dencun.

A parent without the blob gas fields passes 0 for its excess, blob gas used and base fee.

The header stores it in 64 bits ([EIP-4844][eip-4844]), so `2^64` or more makes the header invalid.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#header-extension
[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#functions -/
def calcExcessBlobGas (fork : Fork) (blobSchedule : BlobSchedule)
    (parentExcessBlobGas parentBlobGasUsed parentBaseFeePerGas : Nat) : Nat :=
  -- EthLib computes in naturals, where a 64-bit computation fails on an overflow.
  --
  -- A block that is built or simulated takes the result only below `2^64`, and fails otherwise.
  --
  -- With the blob schedules of the forks so far, the excess grows by less than `2^20` per block.
  --
  -- So it cannot reach `2^64` within `2^44` blocks.
  --
  -- The blob schedule is the one of this block, as EIP-7918 asks, at every step.
  --
  -- The target blob gas `T = GAS_PER_BLOB * target`, below `2^64` by the blob schedule's bound.
  let targetBlobGas := GAS_PER_BLOB * blobSchedule.target.toNat
  -- With the parent's excess `e` and blob gas used `u`, the excess is 0 when `e + u < T`.
  --
  -- The sum `e + u` can pass `2^64` while the result stays below.
  --
  -- SOUNDNESS.md records it.
  --
  -- No chain with the blob schedules of the EIPs reaches it.
  if parentExcessBlobGas + parentBlobGasUsed < targetBlobGas then
    0
  -- From Fusaka, the reserve price of EIP-7918 binds when `BLOB_BASE_COST * f > GAS_PER_BLOB * b`.
  --
  -- Before Fusaka, this branch is skipped, as in EIP-4844.
  --
  -- Here `f` is the base fee of the parent, and `b` its base fee per blob gas.
  --
  -- That base fee per blob gas reads the parent's excess with this block's fraction.
  else if fork ≥ .fusaka ∧ BLOB_BASE_COST * parentBaseFeePerGas >
      GAS_PER_BLOB * getBaseFeePerBlobGas blobSchedule parentExcessBlobGas then
    -- The excess is then `e + floor(u * (max - target) / max)`.
    --
    -- Here `max` and `target` are those of the blob blobSchedule.
    --
    -- The blob schedule has `target ≤ max`, so `max - target` never truncates.
    --
    -- The product `u * (max - target)` can pass `2^64` while the result stays below.
    --
    -- SOUNDNESS.md records it.
    --
    -- No chain with the blob schedules of the EIPs reaches it.
    parentExcessBlobGas +
      parentBlobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
        blobSchedule.max.toNat
  else
    -- Otherwise the excess is `e + u - T`.
    parentExcessBlobGas + parentBlobGasUsed - targetBlobGas

end EthLib.Execution.Fees.BlobBaseFee
