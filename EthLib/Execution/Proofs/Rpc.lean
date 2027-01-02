module

public import EthLib.Execution.Proofs.Rpc.Json
public import EthLib.Execution.Proofs.Rpc.Base
public import EthLib.Execution.Proofs.Rpc.BlockParam
public import EthLib.Execution.Proofs.Rpc.Request
public import EthLib.Execution.Proofs.Rpc.Errors
public import EthLib.Execution.Proofs.Rpc.Header
public import EthLib.Execution.Proofs.Rpc.Block
public import EthLib.Execution.Proofs.Rpc.View
public import EthLib.Execution.Proofs.Rpc.Config
public import EthLib.Execution.Proofs.Rpc.Methods
public import EthLib.Execution.Proofs.Rpc.Raw
public import EthLib.Execution.Proofs.Rpc.Account
public import EthLib.Execution.Proofs.Rpc.Call
public import EthLib.Execution.Proofs.Rpc.Capabilities
public import EthLib.Execution.Proofs.Rpc.Estimate
public import EthLib.Execution.Proofs.Rpc.PrecompileEstimate
public import EthLib.Execution.Proofs.Rpc.Simulate
public import EthLib.Execution.Proofs.Rpc.SimulateBlocks
public import EthLib.Execution.Proofs.Rpc.SimulateCalls
public import EthLib.Execution.Proofs.Rpc.SimulateGaps
public import EthLib.Execution.Proofs.Rpc.SimulateViews
public import EthLib.Execution.Proofs.Rpc.Proof
public import EthLib.Execution.Proofs.Rpc.AccessList
public import EthLib.Execution.Proofs.Rpc.Receipt
public import EthLib.Execution.Proofs.Rpc.ReceiptSupply
public import EthLib.Execution.Proofs.Rpc.ReceiptGasBounds
public import EthLib.Execution.Proofs.Rpc.Filter
public import EthLib.Execution.Proofs.Rpc.FilterChanges
public import EthLib.Execution.Proofs.Rpc.FilterCommonHash
public import EthLib.Execution.Proofs.Rpc.FilterLogReplay
public import EthLib.Execution.Proofs.Rpc.Subscribe
public import EthLib.Execution.Proofs.Rpc.BlobFeeCap
public import EthLib.Execution.Proofs.Rpc.Fees
public import EthLib.Execution.Proofs.Rpc.Submit
public import EthLib.Execution.Proofs.Rpc.CallTracer
public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Proofs.Rpc.TraceCall
public import EthLib.Execution.Proofs.Rpc.TraceGas
public import EthLib.Execution.Proofs.Rpc.TraceRefund
public import EthLib.Execution.Proofs.Rpc.TraceSlotnum
public import EthLib.Execution.Proofs.Rpc.TraceView
public import EthLib.Execution.Proofs.Rpc.Eip3155
public import EthLib.Execution.Proofs.Rpc.Transaction
public import EthLib.Execution.Proofs.Rpc.TransactionInfo
public import EthLib.Execution.Proofs.Rpc.TxPool
public import EthLib.Execution.Proofs.Rpc.TxPoolHead

/-!
# `EthLib.Execution.Proofs.Rpc`

Machine-checked properties of the JSON form of the execution types.

It also proves the round trips and the error groups of the execution JSON-RPC API.
-/
