module

public import EthLib.Engine.GetPayload
public import EthLib.Execution.Rpc.Methods

/-!
# `Engine.Testing`

The methods `testing_buildBlockV1` and `testing_commitBlockV1` of the execution JSON-RPC API.

Both build a payload with the payload builder of the Engine API; a commit makes it the new head.

Sources, at commit `074c220` of execution-apis:

- [`testing_buildBlockV1.yaml`][build];
- [`testing_commitBlockV1.yaml`][commit].

[build]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/testing/testing_buildBlockV1.yaml
[commit]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/testing/testing_commitBlockV1.yaml
-/

@[expose] public section

namespace EthLib.Engine

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Rpc
open EthLib.Execution.Blocks (BlockChain BlockError MAX_EXTRA_DATA_BYTES RecentBlock)
open EthLib.Serialization.JsonRpc

/-- The parameters of a build, read from the JSON parameters of a method.

The build method reads the parent hash from its first parameter; a commit takes the head. -/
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
  -- The fields of version 4 of the structure, else those of version 3.
  --
  -- Its base types are those of the JSON-RPC API, not the Engine API, so hex digits are lowercase.
  match payloadAttributesOfJson 4 j (upper := false),
      payloadAttributesOfJson 3 j (upper := false) with
  | .ok a, _ => .ok (4, ⟨_, a⟩)
  | _, .ok a => .ok (3, ⟨_, a⟩)
  | .error e4, .error e3 =>
    -- A field that only version 4 has says that the caller meant that version.
    let present (name : String) := match j.getObjVal? name with
      | .ok .null | .error _ => false
      | .ok _ => true
    let e := if present "slotNumber" || present "targetGasLimit" then e4 else e3
    .error (RpcError.invalidParams s!"payload attributes: {e.message}")

/-- Read the attributes, the transactions and the extra data of a build on a parent hash. -/
def buildOnParams (parentHash : Hash32) (a t e : Json) : Except RpcError BuildBlockParams := do
  let (version, attributes) ← buildBlockAttributes a
  -- The extra data, optional: `bytes`, or `null`.
  --
  -- `ExecutionPayloadV3`: the extra data of a block holds at most 32 bytes.
  let extraData ← ChainView.readParam (nullable (bytes "extra data")) e
  if extraData.any (MAX_EXTRA_DATA_BYTES < ·.size) then
    throw (RpcError.invalidParams "extra data: more than 32 bytes")
  return {
    parentHash, version, attributes, extraData
    -- The transactions: an array of `bytes`, or `null`.
    transactions :=
      ← ChainView.readParam (nullable (array "transactions" (bytes "transaction"))) t }

/-- Read the parameters of the build method, three or four of them. -/
def buildBlockParams (params : List Json) : Except RpcError BuildBlockParams := do
  let (p, a, t, e) ← match params with
    | [p, a, t] => pure (p, a, t, Json.null)
    | [p, a, t, e] => pure (p, a, t, e)
    | [] | [_] | [_, _] => throw (RpcError.invalidParams "missing parameter")
    | _ => throw (RpcError.invalidParams "the method takes at most four parameters")
  -- Parameter 1: `hash32`.
  buildOnParams (← ChainView.readParam (hash32 "parent block hash") p) a t e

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
  -- `commit-block-invalid-transaction.io` expects it too, outside the codes of that method.
  --
  -- EthLib gives that code to any block that cannot be built.
  | .block (.invalidTransaction index e) =>
    invalidInput.toRpcError (some s!"transaction {index}: {inclusionErrorText e}")
  | .block _ => invalidInput.toRpcError (some "the block cannot be built")

/-- The payload form of a raw transaction at `fork`, with its sidecar when it is a network form.

Any other form goes to the block as it is: a blob transaction in block form gives no sidecar. -/
def payloadForm (setup : Cryptography.Kzg.TrustedSetup) (fork : Fork) (bytes : ByteArray) :
    Except Execution.Transactions.NetworkError
      (ByteArray × Option Execution.Transactions.NetworkBlobTransaction) :=
  -- The method takes "raw, signed transactions", which names neither form of a blob transaction.
  --
  -- The raw form of `eth_sendRawTransaction` is the network form, from Dencun.
  match decodeRawTransaction fork bytes with
  | .ok (.network w) => do
    -- EIP-4844 and EIP-7594: the counts, the versioned hashes and the proofs of the sidecar.
    Execution.Transactions.validateNetwork setup fork w
    -- EIP-4844: the block holds the transaction without its blobs, commitments and proofs.
    let payload ← (Execution.Transactions.encodeTransaction (.blob w.tx)).mapError
      (.transaction ∘ .encoding)
    return (payload, some w)
  -- The builder decodes any other form, and refuses one that does not decode.
  | _ => return (bytes, none)

/-- The payload forms of the raw transactions at `fork`, the first at `index`, with their sidecars.

A network form that fails its checks gives invalid parameters. -/
def payloadForms (setup : Cryptography.Kzg.TrustedSetup) (fork : Fork) (index : Nat) :
    List ByteArray →
      Except RpcError (List ByteArray × List Execution.Transactions.NetworkBlobTransaction)
  | [] => pure ([], [])
  | bytes :: rest => do
    -- The method lists `-32602` for invalid parameters, as for a transaction that does not decode.
    let form ← (payloadForm setup fork bytes).mapError fun e =>
      RpcError.invalidParams s!"transactions: transaction {index}: {networkErrorText e}"
    let forms ← payloadForms setup fork (index + 1) rest
    return (form.1 :: forms.1, form.2.toList ++ forms.2)

/-- The payload that the method builds on a chain whose last block is `parent`, with its fork.

It comes with the bundle of the sidecars of its blob transactions that came in network form. -/
def buildBlockOn (setup : Cryptography.Kzg.TrustedSetup) (chain : BlockChain)
    (parent : BlockRecord) (p : BuildBlockParams) :
    Except RpcError ((Σ fork, BuiltPayload fork) × BlobsBundle) := do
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
    targetGasLimit := UInt64.ofNat parent.block.header.gasLimit }
  -- The checks of the attributes against the parent are those of the forkchoice update.
  --
  -- They read only the number and the time of the parent, and fix the fork of the block.
  let head : KnownPayload := {
    parentHash := parent.block.header.parentHash
    valid := true
    number := parent.block.header.number
    timestamp := parent.block.header.timestamp.toNat
    powTotalDifficulty := none }
  let checked ← (checkAttributes chain.config p.version head p.attributes).mapError
    (BuildError.toRpcError ∘ .attributes)
  -- An empty array builds an empty block, and a non-empty array exactly its transactions, in order.
  --
  -- With `null` the client MAY build from its pool; the view holds none, so the block is empty.
  let forms ← payloadForms setup checked.1 0 (p.transactions.getD [])
  -- The payload forms decode at the fork of the attributes.
  let transactions ← (decodeTransactions checked.1 0 forms.1).mapError
    (BuildError.toRpcError ∘ .transaction)
  let built ← (buildPayload chain checked.2 choices transactions).mapError
    (BuildError.toRpcError ∘ .block)
  -- `BlobsBundleV2`: the data of the blob transactions of the payload, in their order.
  --
  -- Its proofs are those of the network forms at the fork: one per cell from Osaka.
  --
  -- Before Osaka they are one per blob: EthLib's choice; the source gives only V2.
  return (⟨checked.1, built⟩, BlobsBundle.ofNetwork forms.2)

/-- The payload that the method builds on the canonical block at an index, with its bundle. -/
def buildBlockAt (v : ChainView) (i : Fin v.canonical.length) (p : BuildBlockParams) :
    Except RpcError ((Σ fork, BuiltPayload fork) × BlobsBundle) :=
  buildBlockOn v.kzgSetup (v.chainAt i i.isLt) v.canonical[i] p

/-- The recent blocks of the chain that ends at the block `r` of the view, oldest first.

They are its ancestors that the view holds, on or off the canonical chain, then `r` itself.

The walk follows at most `n` blocks off the canonical chain. -/
-- The walk of a call gives only hashes; the chain needs recent blocks, found as `buildBlock` does.
def recentTo (v : ChainView) : Nat → BlockRecord → List RecentBlock
  | 0, r => [r.recent]
  | n + 1, r =>
    let parent := r.block.header.parentHash
    match v.canonical.findFinIdx? (·.hash == parent) with
    -- A canonical parent: the chain after it, then the block.
    | some i => (v.chainAt i i.isLt).recent ++ [r.recent]
    | none =>
      match v.side.find? (·.hash == parent) with
      -- A parent off the canonical chain: its own chain, then the block.
      | some q => recentTo v n q ++ [r.recent]
      -- A parent that the view does not hold: the chain starts at the block, as for a call.
      | none => [r.recent]

/-- The chain after a block `r` that the view holds off the canonical chain.

Its state is the state after `r`.

Its recent blocks are the ancestors of `r` that the view holds, then `r`.
-/
def sideChain (v : ChainView) (r : BlockRecord) : BlockChain where
  config := v.config
  state := r.postState
  -- A walk through distinct blocks off the canonical chain takes at most one step per such block.
  recent := recentTo v v.side.length r

/-- The payload that the method builds on the block of a hash, with its fork.

It fails when the view holds no block of that hash, on or off the canonical chain. -/
def buildBlock (v : ChainView) (p : BuildBlockParams) :
    Except RpcError ((Σ fork, BuiltPayload fork) × BlobsBundle) :=
  -- The client MUST build a new execution payload with the block of the parent hash as its parent.
  --
  -- The source sets no condition that this block be canonical.
  match v.canonical.findFinIdx? (·.hash == p.parentHash) with
  | some i => buildBlockAt v i p
  | none =>
    match v.side.find? (·.hash == p.parentHash) with
    | some r => buildBlockOn v.kzgSetup (sideChain v r) r p
    | none => .error (RpcError.invalidParams "unknown parent block")

/-- The result object of the method, as `engine_getPayload` writes it.

It holds the payload and the bundle of the sidecars of its blob transactions in network form. -/
def buildBlockResult : (Σ fork, BuiltPayload fork) × BlobsBundle → Except RpcError Json
  | (⟨fork, built⟩, bundle) => do
    -- The fork is Dencun or later and the extra data fits in 32 bytes, so the form should exist.
    --
    -- No theorem shows it yet, so a missing form gives an internal error.
    let some payload := payloadOfBlock built.block
      | throw (internalError.toRpcError (some "the block has no payload form"))
    -- EthLib never asks to override a builder.
    let response : GetPayloadResponse :=
      { stored := { fork, built, bundle, shouldOverrideBuilder := false }
        payload }
    -- The four fields that the result requires, and the execution requests from Pectra.
    return getPayloadResultJson (response.result (if .pectra ≤ fork then 4 else 3))

/-- Read the parameters of the commit method, two or three of them, for a build on the head.

The parent hash is the hash of the head, which the commit does not read: it builds at the head. -/
def commitBlockParams (v : ChainView) (params : List Json) : Except RpcError BuildBlockParams := do
  let (a, t, e) ← match params with
    | [a, t] => pure (a, t, Json.null)
    | [a, t, e] => pure (a, t, e)
    | [] | [_] => throw (RpcError.invalidParams "missing parameter")
    | _ => throw (RpcError.invalidParams "the method takes at most three parameters")
  -- The client MUST build a new execution payload on top of its current canonical head.
  buildOnParams v.head.hash a t e

/-- The view after a commit: the block built on the head, appended as the new head.

It fails when the block cannot be built, or with an internal error when it has no record. -/
def commitBlock (v : ChainView) (p : BuildBlockParams) : Except RpcError ChainView := do
  -- The block is built on the head with the attributes, the transactions and the extra data.
  --
  -- It is built at the index of the head, so the parent hash of the parameters is not read.
  let (⟨_, built⟩, _) ← buildBlockAt v v.headIndex p
  let hash ← built.block.header.hash.mapError fun _ =>
    internalError.toRpcError (some "the block has no header hash")
  -- The receipts, the logs and the block access list come from the body, run again on the head.
  let record ← (BlockRecord.ofRun (v.chainAt _ v.headIndex.isLt) built.block hash
    built.postState).mapError fun _ => internalError.toRpcError (some "the body of the block fails")
  -- On success, the client MUST insert the block into its database, set it as the canonical head.
  --
  -- The source does not say whether the safe and finalized blocks move, and EthLib keeps them.
  --
  -- Unlike the source, the view emits no chain events: it holds no filters or subscriptions.
  return v.pushHead record

/-- The answer of a testing method, with the view after it, or none for any other method.

A method that fails leaves the view as it was. -/
def dispatchTesting (v : ChainView) (method : String) (params : List Json) :
    Option (Except RpcError Json × ChainView) :=
  match method with
  -- The method MUST NOT modify the canonical chain or the head: the view is left as it is.
  | "testing_buildBlockV1" =>
    some (buildBlockParams params >>= buildBlock v >>= buildBlockResult, v)
  -- The result is the hash of the new head.
  --
  -- A block that cannot be built or applied MUST NOT modify the canonical head.
  | "testing_commitBlockV1" => some <|
    match commitBlockParams v params >>= commitBlock v with
    | .ok v' => (.ok (hash32Json v'.head.hash), v')
    | .error e => (.error e, v)
  | _ => none

/-- The response of the view to a request, with the testing methods, and the view after it.

The view answers any other method and stays as it was. -/
def answerTesting (v : ChainView) (r : Request) : Response × ChainView :=
  let (outcome, v') :=
    (dispatchTesting v r.method r.params).getD (v.dispatchMethod r.method r.params, v)
  ({ id := r.id, outcome }, v')

/-- The response of the view to a request or a batch, with the testing methods, as JSON.

A batch answers its requests in order, each on the view that the one before it left.

The order is EthLib's choice: JSON-RPC 2.0, section 6, allows any order. -/
def serveTesting (v : ChainView) (request : Except String Json) : Option Json × ChainView :=
  (ChainView.serveWith (m := StateM ChainView)
    (fun r => modifyGet fun (v : ChainView) => answerTesting v r) request).run v

end EthLib.Engine
