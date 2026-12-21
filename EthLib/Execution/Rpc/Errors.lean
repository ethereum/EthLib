module

public import EthLib.Serialization.JsonRpc

/-!
# `Execution.Rpc.Errors`

The error codes of the execution JSON-RPC API.

Source: the [error groups][groups], at commit `074c220` of execution-apis.

They give each group, its codes with their messages, and its range.

[groups]: https://github.com/ethereum/execution-apis/tree/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Serialization.JsonRpc (RpcError)

/-- An error code with the message that its group gives it.

Only the code of an error is fixed: the official fixtures show messages other than these. -/
structure ErrorCode where
  /-- The code. -/
  code : Int
  /-- The message of the group. -/
  message : String
  deriving DecidableEq, Repr

/-- A group of error codes, with the range that it declares, if any.

Each group lists codes with a message, and four groups declare a range that holds their codes. -/
structure ErrorGroup where
  /-- The name of the group in the source. -/
  name : String
  /-- The least and the greatest code that the group may use. -/
  range : Option (Int × Int)
  /-- The codes of the group. -/
  errors : List ErrorCode
  deriving DecidableEq, Repr

/-- The code of a request that is not valid JSON, in `rpc-standard-errors.yaml`. -/
def parseError : ErrorCode := { code := -32700, message := "Parse error" }

/-- The code of a request whose method the node does not serve, in `rpc-standard-errors.yaml`. -/
def methodNotFound : ErrorCode := { code := -32601, message := "Method not found" }

/-- The code of a failure of the node, such as a transaction whose sender it cannot recover.

It is in `rpc-standard-errors.yaml`. -/
def internalError : ErrorCode := { code := -32603, message := "Internal error" }

/-- The codes of JSON-RPC 2.0 itself, the group of [`rpc-standard-errors.yaml`][file].

[file]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups/rpc-standard-errors.yaml -/
def rpcStandardErrors : ErrorGroup where
  name := "JSONRPCStandardErrors"
  -- The file declares no range, and the README of the groups gives `-32768` to `-32000`.
  range := none
  errors := [parseError, { code := -32600, message := "Invalid request" }, methodNotFound,
    { code := -32602, message := "Invalid params" }, internalError]

/-- The code of an input that the method rejects, such as a block that is not canonical.

It is in `rpc-non-standard-errors.yaml`. -/
def invalidInput : ErrorCode := { code := -32000, message := "Invalid input" }

/-- The code of a resource that the node does not find, such as an unknown block.

It is in `rpc-non-standard-errors.yaml`.

Some methods list this code beside those of their groups, and it is already in this group. -/
def resourceNotFound : ErrorCode := { code := -32001, message := "Resource not found" }

/-- The code of a transaction that the node rejects for a reason that no other code names.

It is in `rpc-non-standard-errors.yaml`. -/
def transactionRejected : ErrorCode := { code := -32003, message := "Transaction rejected" }

/-- The code of a method that the node does not support, or not for the request's state.

It is in `rpc-non-standard-errors.yaml`. -/
def methodNotSupported : ErrorCode := { code := -32004, message := "Method not supported" }

/-- The codes that JSON-RPC 2.0 leaves to servers, as the execution API uses them.

They are the group of [`rpc-non-standard-errors.yaml`][file].

[file]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups/rpc-non-standard-errors.yaml -/
def rpcNonStandardErrors : ErrorGroup where
  name := "JSONRPCNonStandardErrors"
  -- The file declares no range, and the README of the groups gives `-32099` to `-32000`.
  range := none
  errors := [invalidInput, resourceNotFound,
    { code := -32002, message := "Resource unavailable" }, transactionRejected,
    methodNotSupported, { code := -32005, message := "Limit exceeded" },
    { code := -32006, message := "JSON-RPC version not supported" }]

/-- The code of a nonce below that of the sender, in `execution-errors.yaml`. -/
def nonceTooLow : ErrorCode := { code := 1, message := "Nonce too low" }

/-- The code of a nonce above that of the sender, in `execution-errors.yaml`. -/
def nonceTooHigh : ErrorCode := { code := 2, message := "Nonce too high" }

/-- The code of an execution that ends with REVERT, in `execution-errors.yaml`. -/
def executionReverted : ErrorCode := { code := 3, message := "Execution reverted" }

/-- The code of an execution that meets an invalid opcode, in `execution-errors.yaml`. -/
def invalidOpcode : ErrorCode := { code := 4, message := "Invalid opcode" }

/-- The codes of a failed execution, the group of [`execution-errors.yaml`][file].

[file]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups/execution-errors.yaml -/
def executionErrors : ErrorGroup where
  name := "ExecutionErrors"
  range := some (1, 199)
  errors := [nonceTooLow, nonceTooHigh, executionReverted, invalidOpcode]

/-- The code of a gas limit below the intrinsic gas of its transaction, in `gas-errors.yaml`. -/
def intrinsicGasTooLow : ErrorCode :=
  { code := 800, message := "Intrinsic gas too low / Intrinsic gas exceeds gas limit" }

/-- The code of an execution that runs out of gas, in `gas-errors.yaml`. -/
def ranOutOfGas : ErrorCode := { code := 801, message := "Transaction ran out of gas" }

/-- The code of a gas limit of a transaction above the gas limit of its block.

It is in `gas-errors.yaml`. -/
def gasLimitAboveBlock : ErrorCode :=
  { code := 803, message := "Tx gas limit exceeds max block gas limit" }

/-- The code of a priority fee above the fee cap, in `gas-errors.yaml`. -/
def priorityFeeAboveCap : ErrorCode :=
  { code := 804, message := "Max priority fee per gas higher than max fee per gas" }

/-- The code of a fee cap below the base fee of the block, in `gas-errors.yaml`. -/
def feeCapBelowBaseFee : ErrorCode :=
  { code := 806, message := "Max fee per gas less than block base fee" }

/-- The code of a sender whose balance does not cover the fee and the value.

It is in `gas-errors.yaml`. -/
def insufficientFunds : ErrorCode :=
  { code := 809, message := "Insufficient funds for gas * price + value" }

/-- The codes of gas and fee faults, the group of [`gas-errors.yaml`][file].

[file]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups/gas-errors.yaml -/
def gasErrors : ErrorGroup where
  name := "GasErrors"
  range := some (800, 999)
  errors := [intrinsicGasTooLow, ranOutOfGas,
    { code := 802, message := "Gas price too low / Gas price below configured minimum" },
    gasLimitAboveBlock, priorityFeeAboveCap,
    { code := 805, message := "Gas uint64 overflow" }, feeCapBelowBaseFee,
    { code := 807, message := "Max priority fee per gas higher than 2^256-1" },
    { code := 808, message := "Max fee per gas higher than 2^256-1" }, insufficientFunds]

/-- The code of a transaction whose signature names no sender, in `txpool-errors.yaml`. -/
def invalidSender : ErrorCode := { code := 1001, message := "Invalid sender" }

/-- The codes of the transaction pool, the group of [`txpool-errors.yaml`][file].

[file]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups/txpool-errors.yaml -/
def txPoolErrors : ErrorGroup where
  name := "TxPoolErrors"
  range := some (1000, 1199)
  errors := [{ code := 1000, message := "Already known transaction" }, invalidSender]

/-- The codes of execution in a zero-knowledge prover.

They are the group of [`zk-execution-errors.yaml`][file].

[file]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups/zk-execution-errors.yaml -/
def zkExecutionErrors : ErrorGroup where
  name := "ZkExecutionErrors"
  range := some (2000, 2199)
  errors := [{ code := 2000, message := "Out of counters" }]

/-- Every group of the source: the six files of its [error groups][groups].

[groups]: https://github.com/ethereum/execution-apis/tree/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups -/
def errorGroups : List ErrorGroup :=
  [rpcStandardErrors, rpcNonStandardErrors, executionErrors, gasErrors, txPoolErrors,
    zkExecutionErrors]

/-- The code of history that the node pruned.

Many methods that read blocks, transactions, receipts, logs or traces list it.

Those of `eth` are in [`block.yaml`][block], [`transaction.yaml`][tx] and [`state.yaml`][state].

One more of `eth` is in [`filter.yaml`][filter].

Those of `debug` are in [`getters.yaml`][getters] and [`trace.yaml`][trace].

No group holds it: the methods list it beside the codes of the groups.

[block]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/block.yaml
[tx]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/transaction.yaml
[state]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/state.yaml
[filter]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/filter.yaml
[getters]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/debug/getters.yaml
[trace]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/debug/trace.yaml -/
def prunedHistoryUnavailable : ErrorCode :=
  { code := 4444, message := "Pruned history unavailable" }

/-- The error object of a code, with no data, and its message followed by any `detail`.

A server includes data only when the source declares a schema for it, [§Error data][data].

The source puts human-readable detail in the message.

[data]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/error-groups/README.md#error-data
-/
def ErrorCode.toRpcError (e : ErrorCode) (detail : Option String := none) : RpcError :=
  { code := e.code, message := detail.elim e.message fun d => s!"{e.message}: {d}" }

end EthLib.Execution.Rpc
