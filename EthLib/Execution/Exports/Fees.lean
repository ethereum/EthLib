module

public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.Fees
public import EthLib.Execution.Transactions.BlobGas
public import EthLib.Execution.Transactions.Envelope

/-!
# `Exports.Fees`

C-ABI exports of the base fee and the blob base fee, for the Python C extension.

Their arguments and results are typed Python values, and a number crosses as an `int`.

A fork crosses as its name, and the blob exports read the blob schedule of that fork.

An argument that is not of its type fails with code 0.
-/

public section

namespace EthLib.Execution.Fees.Exports

open EthLib.Base (BlobSchedule Fork)
open EthLib.Exports (Result PyValue UnreadArgument executionForkOfName)
open EthLib.Exports (pyExport rejectArgument toResult)
open EthLib.Execution.Fees.BaseFee (calculateBaseFeePerGas)
open EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.Transactions (calculateDataFee)

/-- The blob schedule of a named fork, from Dencun on. -/
def blobScheduleOfName (name : String) : Result (Fork × BlobSchedule) := do
  -- An unknown fork fails with code 0.
  --
  -- So does PQ, which is not yet specified.
  let fork ← executionForkOfName name.toUTF8
  if h : .dencun ≤ fork then
    pure (fork, blobSchedule fork h)
  else
    -- A fork before Dencun has no blobs, so it fails with code 0.
    rejectArgument none "a fork before dencun has no blob schedule"

/-- The base fee per gas of a block, from its parent's gas limit, gas used and base fee. -/
@[export eth_fees_base_fee_per_gas]
def baseFeePerGasExport (args : PyValue) : Result PyValue :=
  pyExport (fun ((gasLimit, gasUsed, baseFee) : Nat × Nat × Nat) =>
    pure (calculateBaseFeePerGas gasLimit gasUsed baseFee)) args

/-- `factor * e^(numerator / denominator)`, the integer approximation of EIP-4844.

A denominator of 0 fails with code 0, as the EIP fails on its division by 0. -/
@[export eth_fees_fake_exponential]
def fakeExponentialExport (args : PyValue) : Result PyValue :=
  pyExport (fun ((factor, numerator, denominator) : Nat × Nat × Nat) =>
    if hd : 0 < denominator then
      pure (fakeExponential factor numerator denominator hd)
    else
      rejectArgument none "the denominator is 0") args

/-- The base fee per blob gas at an excess, under the blob schedule of a fork. -/
def baseFeePerBlobGasOf (args : String × Nat) : Result Nat := do
  let (fork, excess) := args
  let (_, blobSchedule) ← blobScheduleOfName fork
  pure (getBaseFeePerBlobGas blobSchedule excess)

/-- The base fee per blob gas at an excess, under the blob schedule of a fork.

The arguments are the name of the fork and the excess blob gas. -/
@[export eth_fees_base_fee_per_blob_gas]
def baseFeePerBlobGasExport (args : PyValue) : Result PyValue :=
  pyExport baseFeePerBlobGasOf args

/-- The excess blob gas of a block at a fork, from its parent's excess, blob gas and base fee. -/
def excessBlobGasOf (args : String × Nat × Nat × Nat) : Result Nat := do
  let (fork, excess, used, baseFee) := args
  let (fork, blobSchedule) ← blobScheduleOfName fork
  pure (calcExcessBlobGas fork blobSchedule excess used baseFee)

/-- The excess blob gas of a block at a fork, from its parent's excess, blob gas and base fee.

The arguments are the name of the fork, then the three numbers of the parent. -/
@[export eth_fees_excess_blob_gas]
def excessBlobGasExport (args : PyValue) : Result PyValue :=
  pyExport excessBlobGasOf args

/-- The fee of the blobs of a transaction, decoded at a fork, at an excess blob gas. -/
def blobDataFeeOf (args : String × Nat × ByteArray) : Result Nat := do
  let (fork, excess, tx) := args
  let (fork, blobSchedule) ← blobScheduleOfName fork
  -- A transaction that does not decode at the fork fails with code 0.
  let tx ← toResult none ((Transactions.decodeTransaction fork tx).mapError
    fun e => UnreadArgument.mk s!"transaction rejected: {reprStr e}")
  pure (calculateDataFee blobSchedule excess tx)

/-- The fee of the blobs of a transaction, decoded at a fork, at an excess blob gas.

The arguments are the name of the fork, the excess blob gas and the transaction. -/
@[export eth_fees_blob_data_fee]
def blobDataFeeExport (args : PyValue) : Result PyValue :=
  pyExport blobDataFeeOf args

end EthLib.Execution.Fees.Exports
