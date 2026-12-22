module

public import EthLib.Execution.Rpc.Account
public import EthLib.Execution.Rpc.Block
public import EthLib.Execution.Rpc.CallTracer
public import EthLib.Execution.Rpc.Trace
public import EthLib.Execution.Rpc.TransactionInfo

/-!
# `Execution.Rpc.TraceView`

The debug methods that trace transactions, and the JSON of their answers.

They trace with the opcode logger, or with the call tracer when the request names it.

Sources, at commit `074c220` of execution-apis:

- [`trace.yaml`][methods]: the methods, and the error for block 0
- [`opcode-tracer.yaml`][schema]: the answers of the opcode logger
- [`call-tracer.yaml`][calls]: the answers of the call tracer

[methods]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/debug/trace.yaml
[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml
[calls]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm (EvmError)
open EthLib.Serialization.JsonRpc

/-! ## The configuration -/

/-- The tracer of a request: the opcode logger, or the call tracer. -/
inductive TracerChoice where
  /-- The opcode logger, with its configuration. -/
  | opcode (config : TraceConfig)
  /-- The call tracer, with its configuration. -/
  | call (config : CallTracerConfig)

/-- The configuration of the call tracer, from the field `tracerConfig` of a request.

Each option is false when absent; other keys are read and left aside, as the source allows. -/
def callTracerConfig (j : Json) : Read CallTracerConfig := do
  let fs ← fields "tracerConfig" j
  let flag (name : String) : Read Bool := ((fs.lookup name).mapM (bool name)).map (·.getD false)
  return { onlyTopCall := ← flag "onlyTopCall", withLog := ← flag "withLog" }

/-- The tracer of a request, with its configuration.

An absent or empty tracer name runs the opcode logger, and `callTracer` the call tracer.

The call tracer ignores the options of the opcode logger, as the source says.

A request for any other named tracer fails, since the source leaves their output out of scope. -/
def traceConfig (j : Json) : Read TracerChoice := do
  let fs ← fields "trace config" j
  let flag (name : String) : Read Bool :=
    match fs.lookup name with
    | some v => bool name v
    | none => pure false
  let tracer ← (fs.lookup "tracer").mapM (string "tracer")
  -- Any named tracer but the call tracer fails.
  if let some name := tracer then
    unless name.isEmpty || name = "callTracer" do reject "tracer: named tracers are not supported"
  -- The timeout and the debug flag are read and left aside.
  if let some t := fs.lookup "timeout" then discard <| string "timeout" t
  if let some d := fs.lookup "debug" then discard <| bool "debug" d
  -- The call tracer reads its configuration, and the options of the opcode logger do not apply.
  if tracer = some "callTracer" then
    return .call (← ((fs.lookup "tracerConfig").mapM callTracerConfig).map (·.getD {}))
  -- The configuration of a named tracer is read and left aside.
  if let some c := fs.lookup "tracerConfig" then discard <| fields "tracerConfig" c
  -- The step limit: an integer of at least 0, and 0, the default, means no limit.
  let limit ← match fs.lookup "limit" with
    | some v => do
      let n ← integer "limit" v
      if n < 0 then reject "limit: negative" else pure n.toNat
    | none => pure 0
  -- Each flag is false by default.
  return .opcode { disableStack := ← flag "disableStack", enableMemory := ← flag "enableMemory"
                   enableReturnData := ← flag "enableReturnData"
                   disableStorage := ← flag "disableStorage", limit }

/-! ## The JSON of the answers -/

/-- The text of the error of a step.

The text is a choice of this specification, since the source fixes none. -/
def stepErrorText : EvmError → String
  | .stackUnderflow => "stack underflow"
  | .stackOverflow => "stack overflow"
  | .outOfGas => "out of gas"
  | .invalidOpcode _ => "invalid opcode"
  | .invalidJumpDest .. => "invalid jump destination"
  | .writeInStaticContext => "write protection"
  | .outOfBoundsRead .. => "return data out of bounds"
  | .invalidParameter .. => "invalid parameter"
  | .invalidContractPrefix => "invalid code: must not begin with 0xef"
  | .addressCollision .. => "contract address collision"
  | .precompile .. => "precompile failed"
  | .revert => "execution reverted"
  | .state _ => "state error"
  | .unspecifiedOpcode _ => "unspecified opcode"
  | .encoding _ => "encoding error"
  | .forkNotYetSpecified _ => "fork not yet specified"
  | .wordOverflow _ => "value above a word"
  | .unknownBlockHash _ => "block hash unknown"
  | .unavailable => "value unavailable"
  | .selfDelegateWithoutDelegation => "self delegate without delegation"
  | .selfDelegateToZero => "self delegate to the zero address"
  | .impureInstruction _ => "instruction outside the pure context"
  | .protocolVerifierCall _ => "call to a protocol verifier"
  | .selfDelegateWithOutput => "self delegate with returned code"

/-- Memory as words of 32 bytes, the last one padded with zeros. -/
def memoryWords (memory : ByteArray) : List Json :=
  -- Chunks of 32 bytes, chunk `i` from offset `32 i`, each written as a 32-byte word.
  (List.range ((memory.size + 31) / 32)).map fun i =>
    dataJson ((List.range 32).map fun j => byteAtOrZero memory (32 * i + j))

/-- The JSON of an entry of the opcode logger.

The refund counter is given only when it is not zero, as the [entry schema][schema] requires.

Empty memory and empty return data are left out.

The schema requires that.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml#L112-L259
-/
def structLogJson (e : StructLog) : Json :=
  Json.mkObj <|
    -- The five required fields.
    [("pc", Json.num e.pc), ("op", .str e.op), ("gas", Json.num e.gas),
      ("gasCost", Json.num e.gasCost), ("depth", Json.num e.depth)] ++
    -- The error only when there is one, never as null or an empty string.
    (e.error.map fun err => [("error", Json.str (stepErrorText err))]).getD [] ++
    -- The refund only when it is not zero, as the schema requires.
    (if e.refund = 0 then [] else [("refund", Json.num e.refund)]) ++
    -- The stack when recorded, bottom first.
    (e.stack.map fun s => [("stack", listJson (quantityJson ·.toNat) s)]).getD [] ++
    -- The memory and the return data when recorded and not empty, as the schema requires.
    ((e.memory.filter (·.size ≠ 0)).map fun m =>
      [("memory", Json.arr (memoryWords m).toArray)]).getD [] ++
    ((e.returnData.filter (·.size ≠ 0)).map fun d => [("returnData", dataJson d.toList)]).getD [] ++
    -- The storage when recorded, with each key and value as a 32-byte word.
    (e.storage.map fun slots =>
      [("storage", Json.mkObj (slots.map fun (k, v) => (hexString k.toList, wordJson v)))]).getD []

/-- The JSON of the opcode trace of a transaction. -/
def transactionTraceJson (t : TransactionTrace) : Json :=
  Json.mkObj
    [("gas", Json.num t.gas), ("failed", .bool t.failed),
      ("returnValue", dataJson t.returnValue.toList),
      ("structLogs", Json.arr (t.structLogs.map structLogJson))]

/-- The JSON of the traces of a block, each with the hash of its transaction. -/
def blockTraceJson (traces : List (Hash32 × Json)) : Json :=
  listJson (fun (h, t) => Json.mkObj [("txHash", hash32Json h), ("result", t)]) traces

/-! ## The JSON of the call tracer -/

/-- The name of the type of a frame, from the types that the [call tracer][calls] lists.

That list has SELFDESTRUCT and no SENDALL, so EthLib keeps SELFDESTRUCT for SENDALL.

[calls]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L50-L63 -/
def frameKindName : FrameKind → String
  | .call => "CALL"
  | .callcode => "CALLCODE"
  | .delegatecall => "DELEGATECALL"
  | .staticcall => "STATICCALL"
  | .create => "CREATE"
  | .create2 => "CREATE2"
  | .selfdestruct => "SELFDESTRUCT"

/-- The text of the error of a frame.

A revert is `execution reverted`, as the source requires; every other text is EthLib's own. -/
def frameErrorText : FrameError → String
  | .halt e => stepErrorText e
  | .insufficientBalance => "insufficient balance for transfer"
  | .depth => "max call depth exceeded"
  | .nonceOverflow => "nonce overflow"

/-- The string of an `Error(string)` revert, from the ABI encoding of its argument.

The argument is a head of 32 bytes, the offset of the tail, then at that offset the tail.

The tail is the length in 32 bytes, then the bytes of the string.

It is none when the data is too short for that, or when the bytes are not UTF-8. -/
def abiString (payload : List UInt8) : Option String := do
  -- The offset of the tail, then its length, each a word of 32 bytes.
  let offset := ByteOrder.ofBE (payload.take 32)
  guard (32 ≤ payload.length ∧ offset + 32 ≤ payload.length)
  let tail := payload.drop offset
  let length := ByteOrder.ofBE (tail.take 32)
  guard (32 + length ≤ tail.length)
  String.fromUTF8? ⟨(tail.drop 32 |>.take length).toArray⟩

/-- The reason of a revert with the data `output`, or none when the data decodes as neither form.

`Error(string)` gives its string, when it is not empty.

`Panic(uint256)` gives its code, in a text of EthLib's choice, since the source leaves it free.

The selectors are the first four bytes of the Keccak-256 hash of each signature. -/
def revertReason (output : ByteArray) : Option String :=
  match output.toList with
  -- `0x08c379a0`, the selector of `Error(string)`.
  | 0x08 :: 0xc3 :: 0x79 :: 0xa0 :: payload => (abiString payload).filter (!·.isEmpty)
  -- `0x4e487b71`, the selector of `Panic(uint256)`, then the code as a word of 32 bytes.
  | 0x4e :: 0x48 :: 0x7b :: 0x71 :: payload =>
    if 32 ≤ payload.length then
      some s!"panic code 0x{String.ofList (Nat.toDigits 16 (ByteOrder.ofBE (payload.take 32)))}"
    else none
  | _ => none

/-- The JSON of a log of a frame. -/
def callLogJson (l : CallLog) : Json :=
  Json.mkObj
    [("address", dataJson l.address.toList), ("topics", listJson hash32Json l.topics),
      ("data", dataJson l.data.toList), ("position", quantityJson l.position),
      ("index", quantityJson l.index)]

/-- The JSON of a frame of the call trace, with its frames.

A field that the source omits when empty or absent is left out, never written as null. -/
def callFrameJson (frame : CallFrame) : Json :=
  Json.mkObj <|
    -- The required fields: the type, the sender, the gas, the gas used and the input.
    [("type", .str (frameKindName frame.kind)), ("from", dataJson frame.sender.toList),
      ("gas", quantityJson frame.gas), ("gasUsed", quantityJson frame.gasUsed),
      ("input", dataJson frame.input.toList)] ++
    -- The recipient, absent for a creation that failed.
    (frame.to.map fun a => [("to", dataJson a.toList)]).getD [] ++
    -- The value, absent for STATICCALL.
    (frame.value.map fun v => [("value", quantityJson v.toNat)]).getD [] ++
    -- The output only when it is not empty.
    (if frame.output.size = 0 then [] else [("output", dataJson frame.output.toList)]) ++
    -- The error, and for a revert the reason that its data decodes to, if any.
    (frame.error.map fun e => [("error", .str (frameErrorText e))]).getD [] ++
    (match frame.error with
      | some (.halt .revert) =>
        ((revertReason frame.output).map fun r => [("revertReason", .str r)]).getD []
      | _ => []) ++
    -- The frames and the logs only when there are some.
    (if frame.calls.isEmpty then []
      else [("calls", .arr (frame.calls.attach.map fun ⟨c, _⟩ => callFrameJson c).toArray)]) ++
    (if frame.logs.isEmpty then [] else [("logs", listJson callLogJson frame.logs)])
termination_by sizeOf frame
decreasing_by
  have := List.sizeOf_lt_of_mem ‹c ∈ frame.calls›
  cases frame
  simp_all only [CallFrame.mk.sizeOf_spec]
  omega

/-- The JSON traces of the transactions of `block` on `chain`, with the tracer of a request. -/
def TracerChoice.traceBlock (choice : TracerChoice) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transactions.Transaction) : Except BlockError (List Json) :=
  match choice with
  | .opcode config => (Rpc.traceBlock config chain block).map (·.map transactionTraceJson)
  | .call config => (callTraceBlock config chain block).map (·.map callFrameJson)

/-- The JSON trace of the transaction at `index` of `block`, with the tracer of a request. -/
def TracerChoice.traceTransactionAt (choice : TracerChoice) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transactions.Transaction) (index : Nat) :
    Except BlockError (Option Json) :=
  match choice with
  | .opcode config =>
    (Rpc.traceTransactionAt config chain block index).map (·.map transactionTraceJson)
  | .call config => (callTraceTransactionAt config chain block index).map (·.map callFrameJson)

/-! ## The methods -/

namespace ChainView

/-- The chain that a block runs on, when the node holds its parent on the canonical chain.

A parent off the canonical chain has no chain in the view, so its child is not traced. -/
def parentChain (v : ChainView) (r : BlockRecord) : Option BlockChain :=
  (List.finRange v.canonical.length).findSome? fun (i : Fin v.canonical.length) =>
    if v.canonical[i.val].hash == r.block.header.parentHash then some (v.chainAt i.val i.isLt)
    else none

/-- The error for block 0, with the code and the message of the official genesis fixture. -/
def genesisNotTraceable : RpcError :=
  invalidInput.toRpcError (some "genesis is not traceable")

/-- The chain that a block runs on, or the error when it cannot be traced.

Block 0 fails, and so does a block whose parent the node does not hold. -/
def traceChain (v : ChainView) (r : BlockRecord) : Except RpcError BlockChain :=
  -- Block 0 has no parent, and the methods answer it with an error, as the source asks.
  if r.block.header.number = 0 then .error genesisNotTraceable
  -- Else the block runs on the state of its parent on the canonical chain.
  --
  -- A block is traced on the state of its parent, so the node must hold the parent.
  --
  -- Without that parent, the answer is the error of pruned history, 4444.
  else match v.parentChain r with
    | some chain => .ok chain
    | none => .error (prunedHistoryUnavailable.toRpcError none)

/-- The error of a block that fails to run.

A valid view never gives it for a canonical block. -/
def runFailed : RpcError :=
  internalError.toRpcError (some "the block fails to run")

/-- The error when the first `count` transactions of a block read a block hash that the node lacks.

The chain of the view may lack hashes of the window of BLOCKHASH, when the node holds fewer blocks.

Such a hash has no answer: code 4444, EthLib's choice. -/
def checkHashes (chain : BlockChain) {fork : Fork} (block : Block fork Transactions.Transaction)
    (count : Nat) : Except RpcError Unit :=
  -- The transactions run once more, with an observer that stops at such a read.
  --
  -- So a trace runs them twice, and the trace itself is that of the run with no such check.
  --
  -- A run that fails for another reason is left to the trace, which reports it.
  match do
    let (env, body) ← bodyStart chain block
    applyTransactionsWith hashGuardedBody env body (block.transactions.take count) with
  | .error (.aborted (.unknownBlockHash n)) => .error (unknownHashError n)
  | _ => .ok ()

/-- The traces of the transactions of a block, each with its hash. -/
def traceBlockRecord (v : ChainView) (choice : TracerChoice) (r : BlockRecord) :
    Except RpcError (List (Hash32 × Json)) := do
  let chain ← v.traceChain r
  checkHashes chain r.block r.block.transactions.length
  let traces ← (choice.traceBlock chain r.block).mapError fun _ => runFailed
  return (← r.transactionHashes).zip traces

/-- The error for a block that the node does not hold. -/
def blockNotFound : RpcError :=
  invalidInput.toRpcError (some "block not found")

/-- The traces of the block that a parameter names.

A number below the lowest block of the node names pruned history. -/
def traceBlockByParam (v : ChainView) (choice : TracerChoice) (p : BlockParam) :
    Except RpcError (List (Hash32 × Json)) := do
  match ← v.resolve p with
  | some r => v.traceBlockRecord choice r
  -- A block that the node does not hold: block 0, a number below its lowest block, or not found.
  | none =>
    match p with
    | .number 0 => .error genesisNotTraceable
    | .number n =>
      if n < v.lowest.block.header.number then .error (prunedHistoryUnavailable.toRpcError none)
      else .error blockNotFound
    | _ => .error blockNotFound

/-- The trace of the transaction with a hash, in the first canonical block that holds it. -/
def traceTransactionByHash (v : ChainView) (choice : TracerChoice) (hash : Hash32) :
    Except RpcError Json := do
  match v.findTransaction hash with
  | none => .error (invalidInput.toRpcError (some "transaction not found"))
  | some (r, _, index) =>
    let chain ← v.traceChain r
    checkHashes chain r.block (index + 1)
    match ← (choice.traceTransactionAt chain r.block index).mapError fun _ => runFailed with
    | some trace => return trace
    | none => .error runFailed

end ChainView

end EthLib.Execution.Rpc
