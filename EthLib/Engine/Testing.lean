module

public import EthLib.Engine.GetPayload
public import EthLib.Execution.Rpc.Methods

/-!
# `Engine.Testing`

The method `testing_buildBlockV1` of the execution JSON-RPC API, served from a chain view.

It builds a payload on a block of the view, with the payload builder of the Engine API.

Source: [`testing_buildBlockV1.yaml`][build], at commit `074c220` of execution-apis.

[build]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/testing/testing_buildBlockV1.yaml
-/

@[expose] public section

namespace EthLib.Engine

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Rpc
open EthLib.Execution.Blocks (BlockError MAX_EXTRA_DATA_BYTES)
open EthLib.Serialization.JsonRpc

/-- The four parameters of the method, in order. -/
structure BuildBlockParams where
  /-- The hash of the block to build on. -/
  parentHash : Hash32
  /-- The version of the structure of the attributes: 3 or 4 when read from JSON.

  The checks of the attributes are those of that version of the forkchoice update. -/
  version : Nat
  /-- The payload attributes, at the fork of their structure. -/
  attributes : Σ fork, PayloadAttributes fork
  /-- The raw transactions of the block, or none for `null`. -/
  transactions : Option (List ByteArray)
  /-- The extra data of the block, or none when it is absent or `null`. -/
  extraData : Option ByteArray

/-- The payload attributes of the method, with the version of their structure.

The structure is `PayloadAttributesV3`, with `slotNumber` and `targetGasLimit` from Glamsterdam.

Stricter than the source: the attributes hold exactly the fields of version 3 or of version 4.

So a build before Dencun is refused.

With both new fields, the attributes are those of Glamsterdam. -/
def buildBlockAttributes (j : Json) : Except RpcError (Nat × (Σ fork, PayloadAttributes fork)) :=
  -- Parameter 2: the fields of version 4 of the structure, else those of version 3.
  match payloadAttributesOfJson 4 j, payloadAttributesOfJson 3 j with
  | .ok a, _ => .ok (4, ⟨_, a⟩)
  | _, .ok a => .ok (3, ⟨_, a⟩)
  | .error e4, .error e3 =>
    -- A field that only version 4 has says that the caller meant that version.
    let present (name : String) := match j.getObjVal? name with
      | .ok .null | .error _ => false
      | .ok _ => true
    let e := if present "slotNumber" || present "targetGasLimit" then e4 else e3
    .error (RpcError.invalidParams s!"payload attributes: {e.message}")

/-- Read the parameters of the method, three or four of them. -/
def buildBlockParams (params : List Json) : Except RpcError BuildBlockParams := do
  let (p, a, t, e) ← match params with
    | [p, a, t] => pure (p, a, t, Json.null)
    | [p, a, t, e] => pure (p, a, t, e)
    | [] | [_] | [_, _] => throw (RpcError.invalidParams "missing parameter")
    | _ => throw (RpcError.invalidParams "the method takes at most four parameters")
  let (version, attributes) ← buildBlockAttributes a
  -- Parameter 4, optional: `bytes`, or `null`.
  --
  -- `ExecutionPayloadV3`: the extra data of a block holds at most 32 bytes.
  let extraData ← ChainView.readParam (nullable (bytes "extra data")) e
  if extraData.any (MAX_EXTRA_DATA_BYTES < ·.size) then
    throw (RpcError.invalidParams "extra data: more than 32 bytes")
  return {
    version, attributes, extraData
    -- Parameter 1: `hash32`.
    parentHash := ← ChainView.readParam (hash32 "parent block hash") p
    -- Parameter 3: an array of `bytes`, or `null`.
    transactions :=
      ← ChainView.readParam (nullable (array "transactions" (bytes "transaction"))) t }

/-- The error of a build that fails: invalid parameters, or `-32000` for a block not built.

The message gives the reason. -/
def BuildError.toRpcError : BuildError → RpcError
  -- Attributes that fail the checks against the parent, or a transaction that does not decode.
  --
  -- A transaction decodes at the fork of the attributes.
  | .attributes e => RpcError.invalidParams s!"payload attributes: {e.message}"
  | .transaction _ => RpcError.invalidParams "transactions: a transaction does not decode"
  -- `build-block-invalid-transaction.io` expects `-32000`, outside the codes the method lists.
  --
  -- EthLib gives that code to any block that cannot be built.
  | .block (.invalidTransaction index e) =>
    invalidInput.toRpcError (some s!"transaction {index}: {inclusionErrorText e}")
  | .block _ => invalidInput.toRpcError (some "the block cannot be built")

/-- The payload that the method builds on the canonical block at an index, with its fork. -/
def buildBlockAt (v : ChainView) (i : Fin v.canonical.length) (p : BuildBlockParams) :
    Except RpcError (Σ fork, BuiltPayload fork) :=
  let choices : BuildChoices := {
    -- The fee recipient is the one that the attributes suggest.
    feeRecipient := p.attributes.2.suggestedFeeRecipient
    -- If extra data is provided, the client MUST set the extra data of the payload to it.
    --
    -- Without it, the extra data is empty.
    extraData := p.extraData.getD .empty
    -- Before Glamsterdam the attributes hold no target: EthLib keeps the gas limit of the parent.
    --
    -- The conversion takes the gas limit modulo 2^64, so it keeps every gas limit below that.
    --
    -- From Glamsterdam the target of the attributes replaces this one.
    targetGasLimit := UInt64.ofNat v.canonical[i].block.header.gasLimit }
  -- An empty array builds an empty block, and a non-empty array exactly its transactions, in order.
  --
  -- With `null` the client MAY build from its pool; the view holds none, so the block is empty.
  let transactions := p.transactions.getD []
  -- The checks of the attributes against the parent are those of the forkchoice update.
  (buildPayloadOnChain (v.chainAt i i.isLt) p.version p.attributes choices transactions).mapError
    BuildError.toRpcError

/-- The payload that the method builds on the canonical block of a hash, with its fork.

It fails when the view holds no canonical block of that hash. -/
def buildBlock (v : ChainView) (p : BuildBlockParams) :
    Except RpcError (Σ fork, BuiltPayload fork) :=
  -- The client MUST build a new execution payload with the block of the parent hash as its parent.
  --
  -- EthLib builds on a canonical block, the only kind whose chain the view holds.
  match v.canonical.findFinIdx? (·.hash == p.parentHash) with
  | some i => buildBlockAt v i p
  | none => .error (RpcError.invalidParams "unknown or non-canonical parent block")

/-- The result object of the method for a built payload, as `engine_getPayload` writes it.

The bundle of blobs is empty: the transactions come in payload form, which holds no blob.

So, unlike the bundle that the source asks for, it does not match the blob transactions. -/
def buildBlockResult : (Σ fork, BuiltPayload fork) → Except RpcError Json
  | ⟨fork, built⟩ => do
    -- The fork is Dencun or later and the extra data fits in 32 bytes, so the form should exist.
    --
    -- No theorem shows it yet, so a missing form gives an internal error.
    let some payload := payloadOfBlock built.block
      | throw (internalError.toRpcError (some "the block has no payload form"))
    -- EthLib never asks to override a builder.
    let response : GetPayloadResponse := ⟨⟨fork, built, ⟨[], [], []⟩, false⟩, payload⟩
    -- The four fields that the result requires, and the execution requests from Pectra.
    return getPayloadResultJson (response.result (if .pectra ≤ fork then 4 else 3))

/-- The answer of a testing method, or none for any other method. -/
def dispatchTesting (v : ChainView) (method : String) (params : List Json) :
    Option (Except RpcError Json) :=
  match method with
  -- The method MUST NOT modify the canonical chain or the head: the view is left as it is.
  | "testing_buildBlockV1" => some (buildBlockParams params >>= buildBlock v >>= buildBlockResult)
  | _ => none

/-- The response of the view to a request, with the testing methods. -/
def answerTesting (v : ChainView) (r : Request) : Response :=
  { id := r.id,
    outcome := (dispatchTesting v r.method r.params).getD (v.dispatchMethod r.method r.params) }

/-- The response of the view to a request or a batch, with the testing methods, as JSON. -/
def serveTesting (v : ChainView) (request : Except String Json) : Option Json :=
  ChainView.serveWith (m := Id) (fun r => pure (answerTesting v r)) request

end EthLib.Engine
