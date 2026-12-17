module

public import EthLib.Execution.Rpc.Account
public import EthLib.Execution.Rpc.Block
public import EthLib.Execution.Rpc.Capabilities
public import EthLib.Execution.Rpc.Estimate
public import EthLib.Execution.Rpc.Config
public import EthLib.Execution.Rpc.Fees
public import EthLib.Execution.Rpc.Submit
public import EthLib.Execution.Rpc.AccessList
public import EthLib.Execution.Rpc.Filter
public import EthLib.Execution.Rpc.Proof
public import EthLib.Execution.Rpc.Request
public import EthLib.Execution.Rpc.Simulate.Blocks
public import EthLib.Execution.Rpc.TraceCall
public import EthLib.Execution.Rpc.TransactionInfo

/-!
# `Execution.Rpc.Methods`

The methods of the execution JSON-RPC API that the node serves, each a function of its chain view.

Sources:

- [JSON-RPC 2.0][rpc], sections 4, 5.1 and 6: requests and notifications, error codes, batches
- the schemas in [`src/eth`][eth], at commit `1ca0818` of execution-apis: the parameters

[rpc]: https://www.jsonrpc.org/specification
[eth]: https://github.com/ethereum/execution-apis/tree/1ca0818569467cff85b7f41372f22e728d5daa14/src/eth
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base (Hash32)
open EthLib.Serialization.JsonRpc

namespace ChainView

/-- The number of the head, as `eth_blockNumber` returns it. -/
def blockNumber (v : ChainView) : Json :=
  quantityJson v.head.block.header.number

/-- The chain ID of the configuration, as `eth_chainId` returns it. -/
def chainId (v : ChainView) : Json :=
  quantityJson v.config.chainId.toNat

/-- The network ID, as `net_version` returns it, in decimal.

The schema of the method says that it is usually the chain ID, but may differ from it. -/
def netVersion (v : ChainView) : Json :=
  uintDecimalJson v.networkId

-- A method takes the parameters that its schema lists.
--
-- The source does not say what a method does with more.
--
-- Here a method rejects them with `-32602`.
--
-- A missing parameter, or a parameter that its reader rejects, also gets `-32602`.

/-- The result of a method with no parameter, or the error of extra parameters. -/
def noParams (params : List Json) (result : Json) : Except RpcError Json :=
  if params.isEmpty then .ok result
  else .error (RpcError.invalidParams "the method takes no parameter")

/-- A parameter that a reader reads, or the error of invalid parameters. -/
def readParam {α : Type} (reader : Json → Read α) (j : Json) : Except RpcError α :=
  (reader j).mapError RpcError.invalidParams

/-- The result of a method with one parameter, or the error of a missing or extra parameter. -/
def oneParam (params : List Json) (f : Json → Except RpcError Json) : Except RpcError Json :=
  match params with
  | [a] => f a
  | [] => .error (RpcError.invalidParams "missing parameter")
  | _ => .error (RpcError.invalidParams "the method takes one parameter")

/-- The result of a method with two parameters, or the error of a missing or extra parameter. -/
def twoParams (params : List Json) (f : Json → Json → Except RpcError Json) :
    Except RpcError Json :=
  match params with
  | [a, b] => f a b
  | [] | [_] => .error (RpcError.invalidParams "missing parameter")
  | _ => .error (RpcError.invalidParams "the method takes two parameters")

/-- The optional block parameter that follows the other parameters, `latest` when absent. -/
def optionalBlock : List Json → Except RpcError BlockParam
  | [] => .ok (.tag .latest)
  | [b] => readParam (blockNumberOrTagOrHash "block") b
  | _ => .error (RpcError.invalidParams "too many parameters")

/-- A transaction of a block as JSON, or `null` when there is none. -/
def transactionResult (r : Except RpcError (Option TransactionInfo)) : Except RpcError Json :=
  optionJson transactionInfoJson <$> r

/-- The header object of a block that the node holds, with the hash that the node keeps for it. -/
def headerObject (r : BlockRecord) : Json :=
  Json.mkObj (headerFields r.hash r.block.header)

/-- The header of the block of a hash, canonical or not, or `null` when the node holds none. -/
def headerByHash (v : ChainView) (hash : Hash32) : Json :=
  optionJson headerObject (v.byHash hash)

/-- The header of the block that a number or a tag names, or `null` when there is none.

The tag `pending` gives `null`, as the method says. -/
def headerByNumber (v : ChainView) : BlockParam → Except RpcError Json
  | .tag .pending => .ok notFound
  | p => optionJson headerObject <$> v.resolve p

/-- The block object of the block of a hash, canonical or not, or `null` when there is none. -/
def blockByHash (v : ChainView) (hash : Hash32) (full : Bool) : Except RpcError Json :=
  match v.byHash hash with
  | none => .ok notFound
  | some r => r.blockJson full

/-- The block object of the block that a number or a tag names, or `null` when there is none.

The tag `pending` names the pending block of the view, or gives `null` when there is none. -/
def blockByNumber (v : ChainView) (p : BlockParam) (full : Bool) : Except RpcError Json := do
  match ← v.resolve p with
  | none => return notFound
  | some r => r.blockJson full

/-- The number of transactions of a block as JSON. -/
def transactionCount (r : BlockRecord) : Json :=
  quantityJson r.block.transactions.length

/-- The number of transactions of the block of a hash, or `null` when the node holds none. -/
def transactionCountByHash (v : ChainView) (hash : Hash32) : Json :=
  optionJson transactionCount (v.byHash hash)

/-- The number of transactions of the block that a number or a tag names, or `null` for none. -/
def transactionCountByNumber (v : ChainView) (p : BlockParam) : Except RpcError Json :=
  optionJson transactionCount <$> v.resolve p

/-- The outcome of a method of the view, with its parameters by position.

The node answers a request by the method that it names.

A transaction whose sender or hash the node cannot compute gets `-32603`.

So does a block whose RLP form, or the hash of one of its ommers, the node cannot compute. -/
def dispatchMethod (v : ChainView) (method : String) (params : List Json) : Except RpcError Json :=
  match method with
  | "eth_blockNumber" => noParams params v.blockNumber
  | "eth_chainId" => noParams params v.chainId
  | "eth_config" => noParams params .null >>= fun _ => v.ethConfig
  | "net_version" => noParams params v.netVersion
  | "eth_getTransactionByHash" => oneParam params fun h => do
    transactionResult (v.transactionByHash (← readParam (hash32 "transaction hash") h))
  | "eth_getTransactionByBlockHashAndIndex" => twoParams params fun h i => do
    let block := BlockParam.hash (← readParam (hash32 "block hash") h) false
    transactionResult (v.transactionByBlockAndIndex block (← readParam (uint "index") i))
  | "eth_getTransactionByBlockNumberAndIndex" => twoParams params fun b i => do
    let block ← readParam (blockNumberOrTag "block") b
    transactionResult (v.transactionByBlockAndIndex block (← readParam (uint "index") i))
  | "eth_getHeaderByHash" => oneParam params fun h => do
    return v.headerByHash (← readParam (hash32 "block hash") h)
  | "eth_getHeaderByNumber" => oneParam params fun b => do
    v.headerByNumber (← readParam (blockNumberOrTag "block") b)
  | "eth_getBlockByHash" => twoParams params fun h f => do
    v.blockByHash (← readParam (hash32 "block hash") h) (← readParam (bool "hydrated") f)
  | "eth_getBlockByNumber" => twoParams params fun b f => do
    v.blockByNumber (← readParam (blockNumberOrTag "block") b) (← readParam (bool "hydrated") f)
  | "eth_getBlockTransactionCountByHash" => oneParam params fun h => do
    return v.transactionCountByHash (← readParam (hash32 "block hash") h)
  | "eth_getBlockTransactionCountByNumber" => oneParam params fun b => do
    v.transactionCountByNumber (← readParam (blockNumberOrTag "block") b)
  | "eth_getTransactionReceipt" => oneParam params fun h => do
    optionJson receiptInfoJson <$> v.transactionReceipt (← readParam (hash32 "transaction hash") h)
  | "eth_getBlockReceipts" => oneParam params fun b => do
    let block ← readParam (blockNumberOrTagOrHash "block") b
    optionJson (listJson receiptInfoJson) <$> v.blockReceipts block
  | "eth_getLogs" => oneParam params fun f => do
    listJson (logInfoJson false) <$> v.getLogs (← readParam filterOfJson f)
  | "eth_getBalance" => match params with
    | a :: rest => do
      quantityJson <$> (·.toNat) <$>
        v.balance (← readParam (address "address") a) (← optionalBlock rest)
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "eth_getTransactionCount" => match params with
    | a :: rest => do
      quantityJson <$> v.nonce (← readParam (address "address") a) (← optionalBlock rest)
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "eth_getCode" => match params with
    | a :: rest => do
      (dataJson ·.toList) <$> v.code (← readParam (address "address") a) (← optionalBlock rest)
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "eth_getStorageAt" => match params with
    | a :: k :: rest => do
      let a ← readParam (address "address") a
      wordJson <$> v.storageAt a (← readParam (bytesMax32 "storage key") k) (← optionalBlock rest)
    | _ => .error (RpcError.invalidParams "missing parameter")
  | "eth_getStorageValues" => match params with
    | m :: rest => do
      storageValuesJson <$> v.storageValues (← readParam storageRequests m) (← optionalBlock rest)
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "eth_getProof" => match params with
    | a :: ks :: rest => do
      let a ← readParam (address "address") a
      let keys ← readParam (array "storage keys" (storageKey "storage key")) ks
      -- The block parameter is optional, and `latest` by default.
      accountProofJson <$> v.accountProof a keys (← optionalBlock rest)
    | _ => .error (RpcError.invalidParams "missing parameter")
  | "eth_getBlockAccessList" => oneParam params fun b => do
    v.blockAccessList (← readParam (blockNumberOrTagOrHash "block") b)
  | "debug_getRawBlockAccessList" => oneParam params fun b => do
    (dataJson ·.data.toList) <$>
      v.rawBlockAccessList (← readParam (blockNumberOrTagOrHash "block") b)
  | "eth_call" => match params with
    | t :: rest => do
      let tx ← readParam genericTransaction t
      -- The block parameter is optional, and `latest` by default.
      (dataJson ·.toList) <$> v.ethCall tx (← optionalBlock rest) {}
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "eth_feeHistory" => match params with
    | [c, b, ps] => do
      let count ← readParam (uint "blockCount") c
      let newest ← readParam (blockNumberOrTag "newestBlock") b
      let ps ← readParam (array "rewardPercentiles" percentile) ps
      feeHistoryJson <$> v.feeHistory count newest ps
    | [] | [_] | [_, _] => .error (RpcError.invalidParams "missing parameter")
    | _ => .error (RpcError.invalidParams "the method takes three parameters")
  | "eth_baseFee" => noParams params (quantityJson v.baseFee)
  | "eth_blobBaseFee" => noParams params (quantityJson v.blobBaseFee)
  | "eth_capabilities" => noParams params (capabilitiesJson v.capabilities)
  | "eth_estimateGas" => match params with
    | t :: rest => do
      let tx ← readParam genericTransaction t
      quantityJson <$> v.estimateGas tx (← optionalBlock rest) {}
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "eth_createAccessList" => match params with
    | t :: rest => do
      let tx ← readParam genericTransaction t
      accessListResultJson <$> v.createAccessList tx (← optionalBlock rest) {}
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "eth_sendRawTransaction" => oneParam params fun b => do
    hash32Json <$> v.sendRawTransaction (← readParam (bytes "transaction") b)
  | "eth_simulateV1" => match params with
    | s :: rest => do v.simulate (← readParam simulatePayload s) (← optionalBlock rest) {}
    | [] => .error (RpcError.invalidParams "missing parameter")
  | "debug_getRawHeader" => oneParam params fun b => do
    (dataJson ·.toList) <$> v.rawHeader (← readParam (blockNumberOrTag "block") b)
  | "debug_getRawBlock" => oneParam params fun b => do
    (dataJson ·.toList) <$> v.rawBlock (← readParam (blockNumberOrTag "block") b)
  | "debug_getRawTransaction" => oneParam params fun h => do
    (dataJson ·.toList) <$> v.rawTransaction (← readParam (hash32 "transaction hash") h)
  | "debug_getRawReceipts" => oneParam params fun b => do
    let block ← readParam (blockNumberOrTagOrHash "block") b
    listJson (dataJson ·.toList) <$> v.rawReceipts block
  | "debug_traceTransaction" => match params with
    | [h] | [h, .null] => do
      v.traceTransactionByHash (.opcode {}) (← readParam (hash32 "transaction hash") h)
    | [h, c] => do
      let config ← readParam traceConfig c
      v.traceTransactionByHash config (← readParam (hash32 "transaction hash") h)
    | [] => .error (RpcError.invalidParams "missing parameter")
    | _ => .error (RpcError.invalidParams "the method takes two parameters")
  | "debug_traceBlockByNumber" => match params with
    | [b] | [b, .null] => do
      blockTraceJson <$> v.traceBlockByParam (.opcode {}) (← readParam (blockNumberOrTag "block") b)
    | [b, c] => do
      let config ← readParam traceConfig c
      blockTraceJson <$> v.traceBlockByParam config (← readParam (blockNumberOrTag "block") b)
    | [] => .error (RpcError.invalidParams "missing parameter")
    | _ => .error (RpcError.invalidParams "the method takes two parameters")
  | "debug_traceBlockByHash" => match params with
    | [h] | [h, .null] => do
      let block := BlockParam.hash (← readParam (hash32 "block hash") h) false
      blockTraceJson <$> v.traceBlockByParam (.opcode {}) block
    | [h, c] => do
      let config ← readParam traceConfig c
      let block := BlockParam.hash (← readParam (hash32 "block hash") h) false
      blockTraceJson <$> v.traceBlockByParam config block
    | [] => .error (RpcError.invalidParams "missing parameter")
    | _ => .error (RpcError.invalidParams "the method takes two parameters")
  | "debug_traceCall" => match params with
    | t :: rest => do
      let tx ← readParam genericTransaction t
      -- The block is optional, `latest` by default, and so is the configuration.
      match rest with
      | [] | [.null] => v.traceCall tx (.tag .latest) {} {}
      | [b] | [b, .null] => v.traceCall tx (← optionalBlock [b]) {} {}
      | [.null, c] => v.traceCall tx (.tag .latest) (← readParam traceCallConfig c) {}
      | [b, c] => v.traceCall tx (← optionalBlock [b]) (← readParam traceCallConfig c) {}
      | _ => .error (RpcError.invalidParams "the method takes three parameters")
    | [] => .error (RpcError.invalidParams "missing parameter")
  -- A method that the node does not serve has the error `-32601` of JSON-RPC 2.0.
  | _ => .error (methodNotFound.toRpcError (some method))

/-- The response of the view to a request. -/
def answer (v : ChainView) (r : Request) : Response :=
  { id := r.id, outcome := v.dispatchMethod r.method r.params }

/-- The identifier of a JSON value that is not a valid request, if it has one, else `null`. -/
def idOf : Json → RequestId
  | .obj kvs => match kvs.toList.lookup "id" with
    | some j => (requestId j).toOption.getD .null
    | none => .null
  | _ => .null

/-- Whether a JSON value is a notification: an object of version `2.0` with a method, no id. -/
def isNotification : Json → Bool
  | .obj kvs =>
    let members := kvs.toList
    (members.lookup "id").isNone && jsonrpcVersion members &&
      (match members.lookup "method" with
      | some (.str _) => true
      | _ => false) &&
      -- JSON-RPC 2.0, section 4.2: parameters, when present, are a structured value.
      --
      -- An object with other parameters is no Request object, so it is no notification.
      match members.lookup "params" with
      | none | some (.arr _) | some (.obj _) => true
      | _ => false
  | _ => false

/-- An object with the identifier `null`, which stands in for the missing one of a notification. -/
def withNullId : Json → Json
  | .obj kvs => .obj (kvs.insert "id" .null)
  | j => j

/-- The response to one JSON value, given how to answer a request, or none for a notification.

A notification, a request without an identifier, gets no response, by JSON-RPC 2.0, section 4.1. -/
def answerJsonWith {m : Type → Type} [Monad m] (answer : Request → m Response) (j : Json) :
    m (Option Json) :=
  if isNotification j then
    -- JSON-RPC 2.0, section 4.1: the server still runs a notification, and only sends no reply.
    --
    -- The reader of requests asks for an identifier.
    match request (withNullId j) with
    | .ok r => (fun _ => none) <$> answer r
    | .error _ => pure none
  else (some ∘ responseJson) <$> match request j with
    -- A value that is not a request has the error `-32600`.
    --
    -- So do parameters by name, a request of JSON-RPC 2.0 that this API never uses.
    --
    -- The response carries the identifier of the request if it can be read, else `null`.
    | .error reason => pure { id := idOf j, outcome := .error (RpcError.invalidRequest reason) }
    | .ok r => answer r

/-- The response to a request or a batch, given how to answer a request, as JSON, or none.

The request is the JSON that its text holds, or the reason that the text is not JSON.

A batch, an array of requests, gets the array of the responses to its requests, in order.

Section 6 of JSON-RPC 2.0 says so, and gives no response when all its requests are notifications. -/
def serveWith {m : Type → Type} [Monad m] (answer : Request → m Response)
    (request : Except String Json) : m (Option Json) :=
  match request with
  -- A text that is not JSON has the error `-32700`.
  | .error reason => pure <| some <| responseJson
      { id := .null, outcome := .error (parseError.toRpcError (some reason)) }
  | .ok (.arr items) =>
    -- An empty batch is an invalid request.
    if items.isEmpty then
      pure <| some <| responseJson
        { id := .null, outcome := .error (RpcError.invalidRequest "batch: empty array") }
    else do
      let responses ← items.toList.filterMapM (answerJsonWith answer)
      return if responses.isEmpty then none else some (.arr responses.toArray)
  | .ok j => answerJsonWith answer j

/-- The response of the view to one JSON value, or none for a notification. -/
def answerJson (v : ChainView) (j : Json) : Option Json :=
  answerJsonWith (m := Id) (fun r => pure (v.answer r)) j

/-- The response of the view to a request or a batch, as JSON, or none. -/
def serve (v : ChainView) (request : Except String Json) : Option Json :=
  serveWith (m := Id) (fun r => pure (v.answer r)) request

end ChainView

end EthLib.Execution.Rpc
