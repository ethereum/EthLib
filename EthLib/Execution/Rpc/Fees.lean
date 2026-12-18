module

public import EthLib.Execution.Rpc.Receipt

/-!
# `Execution.Rpc.Fees`

The methods `eth_feeHistory`, `eth_baseFee` and `eth_blobBaseFee`.

The source leaves some points open, and the definitions below say how the methods decide them.

Source for `eth_feeHistory` and `eth_baseFee`: [`fee_market.yaml`][fees], at commit `1ca0818`.

Source for `eth_blobBaseFee`: [`fee_market.yaml`][blobfees], at commit `074c220`.

[fees]: https://github.com/ethereum/execution-apis/blob/1ca0818569467cff85b7f41372f22e728d5daa14/src/eth/fee_market.yaml
[blobfees]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/fee_market.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Fees.BlobBaseFee (chainBlobSchedule getBaseFeePerBlobGas)
open EthLib.Execution.Transactions
  (Transaction effectiveGasPrice frameDisbursement maxBlobGasPerBlock)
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

/-- Whether each percentile of a list is below the next one. -/
def percentilesIncreasing : List Percentile → Bool
  | p :: q :: rest => p.lt q && percentilesIncreasing (q :: rest)
  | _ => true

/-- The tip at a percentile of transactions sorted by tip, each with the gas that it used.

It is the tip of the first transaction at which the gas used so far reaches the percentile.

The percentile is of `total`, the gas used by all of them, and `before` is the gas before these.

The last transaction gives its tip when none before it does, and no transaction gives 0. -/
def tipAt (p : Percentile) (total : Nat) : Nat → List (Nat × Nat) → Nat
  -- No transaction: 0.
  | _, [] => 0
  -- The last transaction gives its tip when none before it reached the share.
  | _, [(tip, _)] => tip
  -- The first transaction at which the gas so far reaches `p / 100` of the total, compared exactly.
  --
  -- That is `p.num * total ≤ (before + gas) * 100 * 10^p.exponent`.
  | before, (tip, gas) :: rest =>
    if !scaledLt ((before + gas) * 100) p.exponent (p.num * total) 0 then tip
    else tipAt p total (before + gas) rest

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

/-- The effective priority fee per gas for `eth_feeHistory`.

For a frame transaction, [EIP-8141][settlement] credits the tip on the gas actually used.

The schema requires an integer, so EthLib rounds down to whole wei per gas.

[settlement]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#transaction-settlement
-/
def tipPerGas (baseFee blobBaseFee : Nat) (tx : Transaction) (gasUsed : Nat) : Nat :=
  match tx with
  | .frame frame =>
    -- EIP-8141, Fee budget. Let the fee check pass and the gas used stay within the maximum.
    --
    -- Then an escrow below the maximum fee covers the full tip.
    --
    -- So the maximum fee gives the same tip after the gas and blob fees burn.
    let paid := frameDisbursement frame frame.fees.maxFee gasUsed baseFee blobBaseFee
    paid.priorityFee / gasUsed
  -- EIP-1559, Specification. Before London the base fee is 0, so the whole price is the tip.
  | _ => effectiveGasPrice baseFee tx - baseFee

namespace BlockRecord

/-- The gas that each transaction of a block used: the growth of the cumulative gas of receipts. -/
def gasUsedList (r : BlockRecord) : List Nat :=
  -- `R[n]_u - R[n - 1]_u`, with `R[-1]_u = 0`, Yellow Paper §12.3.
  let cumulative := r.receipts.map (·.2.cumulativeGasUsed)
  List.zipWith (· - ·) cumulative (0 :: cumulative)

/-- The effective tip per gas of each transaction of a block, with the gas that it used.

The list stops at the shorter of the transactions and the receipts. -/
def tips (r : BlockRecord) (config : ChainConfig) : List (Nat × Nat) :=
  let blobBaseFee := r.blobGasPrice config
  -- EIP-8141, Receipt Encoding. The same gas delta determines the frame tip and its weight.
  List.zipWith (fun tx gas => (tipPerGas r.baseFee blobBaseFee tx gas, gas))
    r.block.transactions r.gasUsedList

/-- The tips of a block in ascending order, each with its gas. -/
def sortedTips (r : BlockRecord) (config : ChainConfig) : List (Nat × Nat) :=
  -- The transactions in ascending order of effective tip per gas, as the method sorts them.
  (r.tips config).mergeSort fun a b => decide (a.1 ≤ b.1)

/-- The tip of a block at each percentile, weighted by gas used, or 0 for an empty block.

The share is of the gas that the receipts of the block record. -/
def rewards (r : BlockRecord) (config : ChainConfig) (ps : List Percentile) : List Nat :=
  let sorted := r.sortedTips config
  ps.map fun p => tipAt p (sorted.map (·.2)).sum 0 sorted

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
  -- Each percentile above the one before, EthLib's reading of monotonically increasing: -32602.
  unless percentilesIncreasing ps do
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
      reward := if ps.isEmpty then none else some (blocks.map (·.rewards v.config ps)) }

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
