module

public import EthLib.Base.ListChain
public import EthLib.Execution.Rpc.Receipt

/-!
# `Execution.Rpc.Fees`

The methods `eth_feeHistory`, `eth_baseFee` and `eth_blobBaseFee`.

The source leaves some points open, and the definitions below say how the methods decide them.

Source of the three methods: [`fee_market.yaml`][fees], at commit `074c220` of execution-apis.

[fees]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/fee_market.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Fees.BlobBaseFee (chainBlobSchedule getBaseFeePerBlobGas)
open EthLib.Execution.Transactions (effectiveGasPrice maxBlobGasPerBlock)
open EthLib.Serialization.JsonRpc

/-- A reward percentile as a decimal: its digits and its number of decimal places.

The reader of the request keeps it from 0 to 100. -/
structure Percentile where
  /-- The digits of the number. -/
  num : Nat
  /-- The number of its decimal places. -/
  exponent : Nat
  deriving DecidableEq, Repr

/-- Whether `a * 10^x` is below `b * 10^y`, without a power of 10 far larger than the operands. -/
def scaledLt (a x b y : Nat) : Bool :=
  -- A JSON number can carry an exponent of billions, which no power of 10 in memory reaches.
  --
  -- So a power is built only when its exponent is at most the bit length of the other side.
  --
  -- Divide both sides by the smaller power of 10, and let `d` be the difference of the exponents.
  if y ≤ x then
    -- Compare `a * 10^d` with `b`.
    --
    -- When `2^d` exceeds `b`, so does `10^d`, and only `a = 0` stays below `b`.
    if b.log2 < x - y then a = 0 && 0 < b else a * 10 ^ (x - y) < b
  else
    -- Compare `a` with `b * 10^d`.
    --
    -- When `2^d` exceeds `a`, so does `10^d`, and any `b` other than 0 makes the right side larger.
    if a.log2 < y - x then 0 < b else a < b * 10 ^ (y - x)

/-- One percentile is below another. -/
def Percentile.lt (p q : Percentile) : Bool :=
  -- `p.num / 10^p.exponent < q.num / 10^q.exponent`, with both sides multiplied by the powers.
  scaledLt p.num q.exponent q.num p.exponent

/-- A reward percentile: a JSON number from 0 to 100.

Any other value makes the request have invalid parameters, code `-32602`. -/
def percentile : Json → Read Percentile
  -- A JSON number `m × 10^-e`, read exactly, from 0 to 100 as the schema bounds it.
  | .num ⟨m, e⟩ =>
    if m < 0 then reject "rewardPercentile: below 0"
    else if scaledLt 100 e m.toNat 0 then reject "rewardPercentile: above 100"
    else pure { num := m.toNat, exponent := e }
  | _ => reject "rewardPercentile: not a number"

namespace Percentile

/-- Round a nonnegative ratio to the nearest integer, with ties to even (IEEE 754-2019 §4.3.1). -/
def roundEven (n d : Nat) : Nat :=
  let q := n / d
  -- Compare 2n with (2q + 1) d, which is 2d times the midpoint of q and q + 1.
  let mid := (2 * q + 1) * d
  if 2 * n < mid ∨ (2 * n = mid ∧ q % 2 = 0) then q else q + 1

/-- Round n/d to 53 significant bits, with a spacing of at least one unit of n/d.

The exponent is unbounded above, so a value of 2^1024 or more does not overflow as in binary64. -/
def roundBinary (n d : Nat) : Nat :=
  -- IEEE 754-2019 §§3.3, 3.6, Table 3.5.
  --
  -- Keep the leading bit and the next 52 bits.
  --
  -- Below the first normal number the spacing stays at one unit.
  let spacing := 2 ^ ((n / d).log2 - 52)
  roundEven n (d * spacing) * spacing

/-- The number of least positive binary64 values in 1 (IEEE 754-2019 §§3.3, 3.6, Table 3.5). -/
def units : Nat :=
  -- The least normal exponent is -1022 and the trailing significand has 52 bits.
  2 ^ (1022 + 52)

/-- The percentile rounded to binary64 (IEEE 754-2019 §5.12.2), in units of 2^-1074. -/
def binaryUnits (p : Percentile) : Nat :=
  let n := p.num * units
  -- If 2n < 2^e, then n / 10^e rounds to zero without constructing the power of ten.
  if (2 * n).log2 < p.exponent then 0 else roundBinary n (10 ^ p.exponent)

/-- The integer gas threshold of [eth_feeHistory][fees] for a reward percentile.

[fees]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/fee_market.yaml#L79-L88
-/
def gasThreshold (p : Percentile) (total : Nat) : Nat :=
  -- IEEE 754-2019 §§4.3, 5.4.1.
  --
  -- Round each operand and each operation to nearest, ties to even.
  --
  -- G is an integer, so its rounded value is still a whole number of gas units.
  let gas := roundBinary total 1
  -- Multiply G by p first, keeping the product in units of 2^-1074.
  let product := roundBinary (gas * p.binaryUnits) 1
  -- Divide by 100 in binary64, then truncate to whole gas.
  roundBinary product 100 / units

end Percentile

/-- The first tip whose cumulative gas reaches the threshold, counting the gas before the list.

Return the last tip if no prefix reaches the threshold, or zero for an empty list. -/
def tipAt (p : Percentile) (total before : Nat) (xs : List (Nat × Nat)) : Nat :=
  go (p.gasThreshold total) before xs
where
  -- Compute the threshold once for the whole walk.
  go (threshold : Nat) : Nat → List (Nat × Nat) → Nat
    | _, [] => 0
    | _, [(tip, _)] => tip
    | used, (tip, gas) :: rest =>
      -- Count the current transaction before comparing with the threshold.
      if threshold ≤ used + gas then tip else go threshold (used + gas) rest

/-- The fee history of a range of blocks that ends at a newest block, before it is written as JSON.

Each ratio is a numerator and a denominator. -/
structure FeeHistory where
  /-- The number of the lowest block of the range. -/
  oldestBlock : Nat
  /-- The base fee per gas of each block, or 0 before London.

  The list ends with the base fee of the block after the newest. -/
  baseFeePerGas : List Nat
  /-- The base fee per blob gas of each block, or 0 before Dencun.

  The list ends with the base fee per blob gas of the block after the newest. -/
  baseFeePerBlobGas : List Nat
  /-- The gas used and the gas limit of each block, for the ratio of the two. -/
  gasUsedRatio : List (Nat × Nat)
  /-- The blob gas used and the most blob gas of each block, for their ratio.

  Before Dencun, both are 0. -/
  blobGasUsedRatio : List (Nat × Nat)
  /-- The effective tip per gas of each block at each requested percentile of its transactions.

  It is none when no percentile is requested. -/
  reward : Option (List (List Nat))
  deriving DecidableEq, Repr

namespace BlockRecord

/-- The gas that each transaction of a block used: the growth of the cumulative gas of receipts. -/
def gasUsedList (r : BlockRecord) : List Nat :=
  -- `R[n]_u - R[n - 1]_u`, with `R[-1]_u = 0`, Yellow Paper §12.3.
  let cumulative := r.receipts.map (·.2.cumulativeGasUsed)
  List.zipWith (· - ·) cumulative (0 :: cumulative)

/-- The effective tip per gas of each transaction of a block, with the gas that it used.

The tip is the price per gas that the transaction pays, minus the base fee of the block.

The list stops at the shorter of the transactions and the receipts. -/
def tips (r : BlockRecord) : List (Nat × Nat) :=
  -- The effective gas price minus the base fee, which is 0 before London.
  --
  -- So before London the tip is the whole gas price.
  (r.block.transactions.map fun tx => effectiveGasPrice r.baseFee tx - r.baseFee).zip
    r.gasUsedList

/-- The tips of a block in ascending order, each with its gas. -/
def sortedTips (r : BlockRecord) : List (Nat × Nat) :=
  -- The transactions in ascending order of effective tip per gas, as the method sorts them.
  r.tips.mergeSort fun a b => decide (a.1 ≤ b.1)

/-- The tip of a block at each percentile, weighted by gas used, or 0 for an empty block.

The threshold is a percentile of the gas that the receipts of the block record. -/
def rewards (r : BlockRecord) (ps : List Percentile) : List Nat :=
  ps.map fun p => tipAt p (r.sortedTips.map (·.2)).sum 0 r.sortedTips

/-- The fork of the block after a block, at the next number and at the time `time`.

The fork is never before the fork of the block itself. -/
def forkAfter (r : BlockRecord) (config : ChainConfig) (time : Nat) : Fork :=
  match config.activeFork (r.block.header.number + 1) time with
  | some fork => if r.fork ≤ fork then fork else r.fork
  | none => r.fork

/-- The fork of the block after a block in which a submission is checked, one second later. -/
def submissionFork (r : BlockRecord) (config : ChainConfig) : Fork :=
  -- A child has the next number and comes a second later at least.
  --
  -- A submission takes that earliest time.
  r.forkAfter config (r.block.header.timestamp.toNat + 1)

/-- The fork that the fee history gives the block after a block.

It is the fork at the next number and at the time of the block itself. -/
def feeHistoryFork (r : BlockRecord) (config : ChainConfig) : Fork :=
  -- The source derives the entries of the next block from the newest block alone.
  --
  -- The time of the next block is not known from it, so EthLib takes the time of the newest block.
  --
  -- That is exact for a fork that activates at a block number, as London does.
  --
  -- A fork or a blob schedule that activates by time after the newest block is not seen.
  r.forkAfter config r.block.header.timestamp.toNat

/-- The base fee per gas that the header rule gives to the block after a block, or 0 before London.

The rule gives the initial base fee to the first London block. -/
def nextBaseFee (r : BlockRecord) (config : ChainConfig) : Nat :=
  -- The base fee of EIP-1559 for the child, the initial one at the first London block.
  if .london ≤ r.feeHistoryFork config then expectedBaseFeeAcross r.block.header else 0

/-- The base fee per blob gas of the block after a block, or 0 before Dencun.

It is that of the excess blob gas that the header rule gives to that block, under one blob schedule.

The blob schedule is that of the chain at the next number and at the time of the block. -/
def nextBlobBaseFee (r : BlockRecord) (config : ChainConfig) : Nat :=
  let fork := r.feeHistoryFork config
  -- The blob schedule at the time of the newest block, as for its fork.
  --
  -- When the blob schedule changes at the next block, the result differs from that block's fee.
  let blobSchedule := chainBlobSchedule config fork (r.block.header.number + 1)
    r.block.header.timestamp.toNat
  if h : .dencun ≤ fork then
    if hLondon : .london ≤ r.fork then
      -- The base fee per blob gas of the excess blob gas that the header rule gives the child.
      getBaseFeePerBlobGas (blobSchedule h)
        (expectedExcessBlobGas hLondon h r.block.header blobSchedule)
    else 0
  else 0

/-- The blob gas used of a block and the most blob gas of a block, both 0 before Dencun. -/
def blobGasRatio (r : BlockRecord) (config : ChainConfig) : Nat × Nat :=
  (parentBlobGasUsed r.block.header, maxBlobGasPerBlock (blockEnvironment config [] r.block.header))

end BlockRecord

namespace ChainView

/-- The blocks of a fee history that ends at a block: those of the node among `count` numbers.

The numbers end at the number of that block.

The blocks are canonical blocks and the pending block, in order.

A block off the canonical chain is never in the range, so it should not be the newest block.

The request names the newest block by number or by tag, so it is canonical or pending. -/
def feeHistoryBlocks (v : ChainView) (count : Nat) (newest : BlockRecord) : List BlockRecord :=
  -- The blocks numbered from `newest - count + 1` to `newest` that the node holds.
  --
  -- The range is shorter when the node holds fewer blocks, as the source allows.
  (v.canonical ++ v.pending.toList).filter fun r =>
    r.block.header.number ≤ newest.block.header.number &&
      newest.block.header.number < r.block.header.number + count

/-- The fee history of up to `count` blocks that end at a block, at some percentiles.

The percentiles must strictly increase, and the node must hold the newest block. -/
def feeHistory (v : ChainView) (count : Nat) (newest : BlockParam) (ps : List Percentile) :
    Except RpcError FeeHistory := do
  -- The source, `eth_feeHistory`: the reward percentiles are a monotonically increasing list.
  --
  -- EthLib reads that as each percentile above the one before, and rejects other lists: -32602.
  unless isChain Percentile.lt ps do
    throw (RpcError.invalidParams "rewardPercentiles: not strictly increasing")
  match ← v.resolve newest with
  -- A newest block that the node does not hold: -32001.
  | none => throw (resourceNotFound.toRpcError (some "newest block not found"))
  | some last =>
    let blocks := v.feeHistoryBlocks count last
    return {
      -- The lowest number of the range, or the one after the newest for an empty range.
      --
      -- A count of 0 gives an empty range.
      oldestBlock := (blocks.head?.map (·.block.header.number)).getD
        (last.block.header.number + 1)
      -- The base fees of each block, then those of the block after the newest.
      --
      -- The descriptions of both lists say that the newest block gives this last value.
      --
      -- That value is the base fee that the header rule gives to a child of the newest block.
      baseFeePerGas := blocks.map (·.baseFee) ++ [last.nextBaseFee v.config]
      baseFeePerBlobGas := blocks.map (·.blobGasPrice v.config) ++ [last.nextBlobBaseFee v.config]
      -- The gas used over the gas limit, and the blob gas used over the most blob gas.
      gasUsedRatio := blocks.map fun r => (r.block.header.gasUsed, r.block.header.gasLimit)
      blobGasUsedRatio := blocks.map (·.blobGasRatio v.config)
      -- The tips at the percentiles, left out when none is requested.
      reward := if ps.isEmpty then none else some (blocks.map (·.rewards ps)) }

/-- The base fee per gas of the block after the head, as `eth_baseFee` returns it.

The header rule gives it, as for the last base fee of a fee history. -/
def baseFee (v : ChainView) : Nat :=
  v.head.nextBaseFee v.config

/-- The base fee per blob gas of the block after the head, or 0 before Dencun.

It uses the blob schedule at the time of the head, as the last entry of a fee history does.

Source: [`fee_market.yaml`][blobfees], `eth_blobBaseFee`.

[blobfees]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/fee_market.yaml
-/
def blobBaseFee (v : ChainView) : Nat :=
  v.head.nextBlobBaseFee v.config

end ChainView

/-- A ratio as JSON, with at most 18 decimal places, rounded down. -/
def feeRatioJson (ratio : Nat × Nat) : Json :=
  -- At most 18 decimal places, rounded down, EthLib's choice, as the schema fixes no precision.
  ratioJson 18 ratio.1 ratio.2

/-- The fee history as the JSON object of the method. -/
def feeHistoryJson (h : FeeHistory) : Json :=
  Json.mkObj ([("oldestBlock", quantityJson h.oldestBlock),
    ("baseFeePerGas", listJson quantityJson h.baseFeePerGas),
    ("baseFeePerBlobGas", listJson quantityJson h.baseFeePerBlobGas),
    ("gasUsedRatio", listJson feeRatioJson h.gasUsedRatio),
    ("blobGasUsedRatio", listJson feeRatioJson h.blobGasUsedRatio)] ++
    match h.reward with
    | some reward => [("reward", listJson (listJson quantityJson) reward)]
    | none => [])

end EthLib.Execution.Rpc
