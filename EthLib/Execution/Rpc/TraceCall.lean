module

public import EthLib.Execution.Rpc.Estimate
public import EthLib.Execution.Rpc.Simulate.Blocks
public import EthLib.Execution.Rpc.TraceView

/-!
# `Execution.Rpc.TraceCall`

The method `debug_traceCall`: the trace of a call on the state after a block.

The call runs as `eth_call` runs it, with the overrides of the state and of the block first.

Sources, at commit `074c220` of execution-apis:

- [`trace.yaml`][methods]: the method
- [`opcode-tracer.yaml`][config]: its configuration, with the overrides

[methods]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/debug/trace.yaml
[config]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Evm
open EthLib.Execution.Transactions

/-- The configuration of `debug_traceCall`: the tracer, and the overrides that apply first. -/
structure TraceCallConfig where
  /-- The tracer and its options. -/
  tracer : TracerChoice := .opcode {}
  /-- The overrides of the accounts, each address at most once. -/
  stateOverrides : List (Address × AccountOverride) := []
  /-- The overrides of the block. -/
  blockOverrides : BlockOverrides := {}

/-- The configuration of `debug_traceCall`, with the overrides of `eth_simulateV1`. -/
def traceCallConfig (j : Json) : Read TraceCallConfig := do
  let fs ← fields "trace call config" j
  return {
    tracer := ← traceConfig j
    stateOverrides := ← ((fs.lookup "stateOverrides").mapM stateOverrides).map (·.getD [])
    blockOverrides := ← ((fs.lookup "blockOverrides").mapM blockOverrides).map (·.getD {}) }

/-- The environment `env` with the fields that the overrides `o` set.

The fork stays that of the block, EthLib's choice, since the source does not say. -/
def BlockOverrides.apply {fork : Fork} (o : BlockOverrides) (env : BlockEnvironment fork) :
    BlockEnvironment fork :=
  -- A field that the overrides do not set keeps the value of the block, as the source says.
  { env with
    number := o.number.getD env.number
    timestamp := (o.time.map (BitVec.ofNat 256)).getD env.timestamp
    gasLimit := o.gasLimit.getD env.gasLimit
    coinbase := o.feeRecipient.getD env.coinbase
    prevRandao := fun h => o.prevRandao.getD (env.prevRandao h)
    baseFeePerGas := fun h => (o.baseFeePerGas.map (·.toNat)).getD (env.baseFeePerGas h)
    blobGasPrice := o.blobBaseFee <|> env.blobGasPrice }

/-- The hashes before block `current`, from those before the block `number` and its own hash.

They run oldest first and end with block `current - 1`, as far back as `before` reaches. -/
def renumberedHashes (before : List Hash32) (hash : Hash32) (number current : Nat) :
    List Hash32 :=
  if current ≤ number then
    -- The blocks from `current` on are not before it.
    before.take (before.length - (number - current))
  else
    -- The named block is now an ancestor, and the blocks between the two do not exist.
    --
    -- The call runs alone, so no block fills the gap, as the configuration of the source says.
    --
    -- BLOCKHASH reads 0 for a block that is not an ancestor, by `P(h, n, a)` of the Yellow Paper.
    --
    -- Its window holds 256 blocks, so at most 256 of those are in it.
    before ++ hash :: List.replicate (min 256 (current - number - 1)) (Vector.replicate 32 0)

/-- The error of a block override of withdrawals, which the method rejects with -32602.

A block applies its withdrawals after its transactions, so they cannot change the call. -/
def withdrawalsOverride : RpcError :=
  RpcError.invalidParams "block override \"withdrawals\" is not supported for this RPC method"

namespace ChainView

/-- The block that a parameter of `debug_traceCall` names, or the error when the node lacks it.

A number below the lowest block of the node names pruned history, 4444.

Any other block that the node lacks is not found: -32000, the code of the official fixture. -/
def traceCallBlock (v : ChainView) (p : BlockParam) : Except RpcError BlockRecord := do
  match ← v.resolve p with
  | some r => return r
  | none =>
    match p with
    | .number n =>
      if n < v.lowest.block.header.number then .error (prunedHistoryUnavailable.toRpcError none)
      else .error blockNotFound
    | _ => .error blockNotFound

/-- The call of a request on the state after the block that `p` names, after the overrides.

The overrides of the accounts and the moves of precompiles follow `eth_simulateV1`.

An override of the number takes the hashes before it from the view. -/
def prepareTraceCall (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (config : TraceCallConfig) (choices : CallChoices) : Except RpcError CallSetup := do
  -- A block override of withdrawals, even an empty one, is an invalid parameter: -32602.
  if config.blockOverrides.withdrawals.isSome then throw withdrawalsOverride
  let r ← v.traceCallBlock p
  let ce := choices.environment v r
  -- The moves of precompiles must name precompiles of the fork, as in a simulation.
  checkMoves ce.fork config.stateOverrides
  -- The overrides of the block, then those of the accounts, as a simulation applies them.
  let blockEnv := config.blockOverrides.apply ce.blockEnv
  -- A new number moves the window of BLOCKHASH, so the hashes move with it.
  let blockEnv := match config.blockOverrides.number with
    | some current =>
      -- A lower number reads up to 256 blocks before it, so the walk goes back that far.
      let number := r.block.header.number
      let before := v.ancestorHashes r (min number (256 + (number - current)))
      { blockEnv with blockHashes := renumberedHashes before r.hash number current }
    | none => blockEnv
  let ce : CallEnvironment := { fork := ce.fork, blockEnv }
  let state := overrideState ce.fork r.postState config.stateOverrides
  prepareCallIn tx ce state choices (simulatedPrecompiles config.stateOverrides)

/-- The answer of `debug_traceCall`: the trace of the call, with the tracer of `config`.

A call that reverts or halts gives its trace, which records the failure, and no error. -/
def traceCall (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (config : TraceCallConfig) (choices : CallChoices) : Except RpcError Json := do
  let s ← v.prepareTraceCall tx p config choices
  match config.tracer with
  | .opcode c =>
    let (o, tracer) ← ((s.runWith (M := StateT Tracer (Except EvmError))
      (fun event => do hashGuard event; modify (Tracer.observe c event))
      (fun refund => modify (Tracer.authorize refund))).run {}).mapError abortError
    return transactionTraceJson
      { gas := callGasUsed s o, failed := o.error.isSome, returnValue := o.output
        structLogs := tracer.logs }
  | .call c =>
    let (o, tracer) ← ((s.runWith (M := StateT CallTracer (Except EvmError))
      (fun event => do hashGuard event; modify (CallTracer.record c event))).run
      (CallTracer.start 0)).mapError abortError
    -- The first log of the call has index 0, as the source says, since no receipt exists.
    return callFrameJson <| tracer.rootFrame
      (if s.transaction.to.isNone then .create else .call) s.sender
      (some s.message.currentTarget) s.transaction.value s.transaction.gas.toNat
      (callGasUsed s o) s.transaction.data o.output o.error

end ChainView

end EthLib.Execution.Rpc
