module

public import EthLib.Execution.Rpc.View
public import EthLib.Execution.Rpc.Header

/-!
# `Execution.Rpc.Capabilities`

The method `eth_capabilities`: the head of a node, and the oldest block of each resource it serves.

Sources, at commit `074c220` of execution-apis:

- [`capabilities.yaml`][method]: the method
- the object `EthCapabilities` of [`capabilities.yaml`][schema]: the head and the six resources

[method]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/capabilities.yaml
[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/capabilities.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base (Hash32)
open EthLib.Serialization.JsonRpc

/-- What a node reports to route queries: its head, and the oldest block that it serves. -/
structure Capabilities where
  /-- The number of the head. -/
  headNumber : Nat
  /-- The hash of the head. -/
  headHash : Hash32
  /-- The oldest block of each resource, the same for all six. -/
  oldestBlock : Nat
  deriving DecidableEq, Repr

/-- The capabilities of a chain view. -/
def ChainView.capabilities (v : ChainView) : Capabilities where
  -- The schema: the head is "the latest block known to the node".
  headNumber := v.head.block.header.number
  headHash := v.head.hash
  -- The view holds each canonical block from its lowest one, with its state, receipts and logs.
  --
  -- So every resource starts at the lowest block.
  oldestBlock := v.lowest.block.header.number

/-- The six resources of the schema.

They are the keys besides `head` that [`EthCapabilities`][schema] requires.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/capabilities.yaml#L1-L36 -/
def capabilityResources : List String :=
  ["state", "tx", "logs", "receipts", "blocks", "stateproofs"]

/-- The capabilities as the object `EthCapabilities`. -/
def capabilitiesJson (c : Capabilities) : Json :=
  -- Each resource is enabled, from the oldest block on.
  --
  -- The view has no rule of deletion, so the optional delete strategy is left out.
  let resource :=
    Json.mkObj [("disabled", .bool false), ("oldestBlock", quantityJson c.oldestBlock)]
  Json.mkObj <|
    ("head", Json.mkObj [("number", quantityJson c.headNumber), ("hash", hash32Json c.headHash)]) ::
      capabilityResources.map (·, resource)

end EthLib.Execution.Rpc
