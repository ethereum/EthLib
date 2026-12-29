module

public import EthLib.Engine.Node.View
public import EthLib.Engine.PayloadBodies

/-!
# `Engine.Node.Bodies`

When each body that the payload body methods read is that of a block of an execution node.

Sources, at commit `074c220` of execution-apis:

- the [payload validation][validation] of Paris, which surfaces no invalid payload
- the methods [by hash][hash] and [by range][range] of Shanghai, which read the canonical chain
- version 2 [by hash][hash-v2] and [by range][range-v2] of Amsterdam, which adds the access list

[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
[hash]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/shanghai.md#engine_getpayloadbodiesbyhashv1
[range]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/shanghai.md#engine_getpayloadbodiesbyrangev1
[hash-v2]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_getpayloadbodiesbyhashv2
[range-v2]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_getpayloadbodiesbyrangev2
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Transactions (encodeTransaction)

/-- The body of a known block in version 1, or none if a transaction has no encoding. -/
def KnownBlock.bodyV1 (b : KnownBlock) : Option ExecutionPayloadBodyV1 := do
  -- EIP-2718: each transaction as its envelope, or a legacy one as its RLP form.
  let transactions ← (b.full.2.transactions.mapM encodeTransaction).toOption
  -- By hash and by range, version 1, step 5: the withdrawals, `null` before Shanghai.
  return { transactions, withdrawals := sinceValue b.full.2.withdrawals }

/-- A body store serves a node when each body is that of a block of the node, never an invalid one.

Its canonical chain is then the chain of the node's head, up to that head, and it may skip blocks.

A node without the body of its head, such as a syncing one, has no serving store.

Each body has the fork of its block: only the content of the access list is free, from Glamsterdam.
-/
structure BodyStore.Serves (store : BodyStore) (node : Node) : Prop where
  -- Payload validation, step 3: no `INVALID` payload over any API endpoint.
  --
  -- By hash, version 1, step 1: each body is that of the block with the requested hash.
  --
  -- A block that the node accepted without running it is not invalid, so it may be served.
  --
  -- Version 2, addition 1: the fork of the body is that of its block.
  --
  -- The node does not keep the block access list, so its content is left free.
  /-- Each body by hash is that of a block that the node knows, and not as invalid. -/
  byHash : ∀ hash body, store.byHash hash = some body →
    ∃ b, node.blocks[hash]? = some b ∧ b.validity ≠ .invalid ∧ body.fork = b.full.1 ∧
      b.bodyV1 = some body.toV1
  -- By range, version 1, step 1: the canonical chain, as the latest forkchoice update selected it.
  --
  -- EthLib reads that update as the last one that applied a head: the others select no chain.
  --
  -- Payload validation, step 3: no `INVALID` payload there either.
  --
  -- Version 2, addition 1: the fork of the body is that of its block.
  /-- Each canonical body is that of a block with its number on the chain of the node's head. -/
  canonical : ∀ number body, store.canonical number = some body →
    ∃ hash b, hash ∈ node.canonicalHashes ∧ node.blocks[hash]? = some b ∧
      b.validity ≠ .invalid ∧ b.toRecentBlock.header.number = number ∧ body.fork = b.full.1 ∧
      b.bodyV1 = some body.toV1
  -- By range, version 1, step 4: no entry past the latest known block of the canonical chain.
  --
  -- The store holds the body of that block, so the node must know its head.
  /-- The node knows its head, and that head is the latest known block of the store. -/
  latest : ∃ b, node.blocks[node.forkchoice.headBlockHash]? = some b ∧
    store.latest = b.toRecentBlock.header.number

end EthLib.Engine
