module

public import EthLib.Execution.Rpc.Methods

/-!
# `Execution.Rpc.TxPool`

The txpool methods of execution JSON-RPC, and [`eth_getTransactionByHash`][lookup] with a pool.

Which transactions a pool keeps is the choice of the node, so the pool is an input here.

The source tells pending from queued transactions by a nonce gap, read here from the account nonce.

Sources: [`pool.yaml`][pool], [`txpool.yaml`][schema] and [`transaction.yaml`][transaction].

The lookup by hash with a pool follows its [method text][lookup].

All four are at commit `074c220` of execution-apis.

[pool]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/txpool/pool.yaml
[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/txpool.yaml
[transaction]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/transaction.yaml
[lookup]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/transaction.yaml#L1-L21
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Transactions

/-- A transaction of the pool, with a sender and a hash, both recovered from it when it is read. -/
structure PoolTransaction where
  /-- The sender that the signature names. -/
  sender : Address
  /-- The hash of the transaction. -/
  hash : Hash32
  /-- The transaction. -/
  tx : Transaction

namespace PoolTransaction

/-- The nonce of the transaction. -/
def nonce (t : PoolTransaction) : Nat :=
  t.tx.nonce.toNat

/-- The sender and the nonce of the transaction: a pool lists one transaction for each. -/
def senderAndNonce (t : PoolTransaction) : Address × Nat :=
  (t.sender, t.nonce)

end PoolTransaction

/-- The transactions of the pool, one per sender and nonce: the first in the order of the pool.

The source does not say which of two such transactions a pool lists. -/
def keepFirst (pool : List PoolTransaction) : List PoolTransaction :=
  pool.eraseDupsBy fun t u => t.senderAndNonce == u.senderAndNonce

/-- The nonces of the transactions of a sender in the pool. -/
def senderNonces (pool : List PoolTransaction) (sender : Address) : List Nat :=
  (pool.filter (·.sender == sender)).map (·.nonce)

/-- The count of the nonces from `n` on, one after another, that a list holds.

It looks at `fuel` nonces at most.

The proofs show that the count is exact when `fuel` is the length of the list. -/
def nonceRun (nonces : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ∈ nonces then nonceRun nonces fuel (n + 1) + 1 else 0

/-- The count of the nonces of a sender that run without a gap from the next nonce of its account.

A list of `k` nonces holds at most `k` nonces one after another, so `k` steps are enough. -/
def pendingRun (pool : List PoolTransaction) (sender : Address) (nextNonce : Nat) : Nat :=
  nonceRun (senderNonces pool sender) (senderNonces pool sender).length nextNonce

/-- Whether a transaction of the pool is pending, given the next nonce of each account.

`pool.yaml`: pending transactions are ready for inclusion in the next blocks.

The nonce of the transaction is at least the next nonce of its sender.

The pool holds a transaction of the sender for every nonce from that next nonce up to its own. -/
def isPending (pool : List PoolTransaction) (nextNonceOf : Address → Nat) (t : PoolTransaction) :
    Bool :=
  nextNonceOf t.sender ≤ t.nonce &&
    t.nonce < nextNonceOf t.sender + pendingRun pool t.sender (nextNonceOf t.sender)

/-- Whether a transaction of the pool is queued, given the next nonce of each account.

`pool.yaml`: queued transactions have nonce gaps and are scheduled for future execution.

A nonce below the next nonce of the account can never be included.

So it is neither pending nor queued.

A nonce at or above the bound of EIP-2681 still counts here: the pool is an input. -/
def isQueued (pool : List PoolTransaction) (nextNonceOf : Address → Nat) (t : PoolTransaction) :
    Bool :=
  nextNonceOf t.sender ≤ t.nonce && !isPending pool nextNonceOf t

/-- The pending and the queued transactions of a pool. -/
structure PoolSplit where
  /-- The transactions ready for inclusion in the next blocks. -/
  pending : List PoolTransaction
  /-- The transactions that wait for a nonce that the pool does not hold. -/
  queued : List PoolTransaction

/-- The split of a pool, given the next nonce of each account. -/
def poolSplit (pool : List PoolTransaction) (nextNonceOf : Address → Nat) : PoolSplit :=
  { pending := (keepFirst pool).filter (isPending pool nextNonceOf)
    queued := (keepFirst pool).filter (isQueued pool nextNonceOf) }

/-- The object `PendingTransactionInfo` of a transaction of the pool.

`txpool.yaml`: the block fields are always `null`.

`transaction.yaml`: the gas price of a transaction outside a block is its maximum fee per gas. -/
def pendingTransactionJson (t : PoolTransaction) : Json :=
  Json.mkObj ([("blockHash", .null), ("blockNumber", .null), ("blockTimestamp", .null),
    ("from", dataJson t.sender.toList), ("hash", hash32Json t.hash),
    ("transactionIndex", .null)] ++ transactionFields t.tx.maxFeePerGas t.tx)

/-- The object `TxpoolContentByAddress`: the transactions of one sender, by nonce in decimal. -/
def byNonceJson (txs : List PoolTransaction) : Json :=
  -- `pool.yaml` sorts by nonce, but an object has no order (RFC 8259, section 1), so none is kept.
  Json.mkObj (txs.map fun t => (toString t.nonce, pendingTransactionJson t))

/-- The object `TxpoolContentAddressMap`: the transactions, by sender, then by nonce. -/
def byAddressJson (txs : List PoolTransaction) : Json :=
  -- `txpool.yaml` leaves the case of an address key free, and the keys here are lowercase.
  Json.mkObj ((txs.map (·.sender)).eraseDups.map fun s =>
    (hexString s.toList, byNonceJson (txs.filter (·.sender == s))))

/-- The object `TxpoolStatus`: the number of pending and of queued transactions. -/
def poolStatusJson (s : PoolSplit) : Json :=
  Json.mkObj [("pending", quantityJson s.pending.length), ("queued", quantityJson s.queued.length)]

/-- The object `TxpoolContent`: the pending and the queued transactions, by sender. -/
def poolContentJson (s : PoolSplit) : Json :=
  Json.mkObj [("pending", byAddressJson s.pending), ("queued", byAddressJson s.queued)]

/-- The object `TxpoolContentFromResult`: the pending and queued transactions of one sender. -/
def poolContentFromJson (s : PoolSplit) (sender : Address) : Json :=
  Json.mkObj [("pending", byNonceJson (s.pending.filter (·.sender == sender))),
    ("queued", byNonceJson (s.queued.filter (·.sender == sender)))]

/-- A transaction that a lookup by hash finds, in a canonical block or in a pool. -/
inductive FoundTransaction where
  /-- A transaction of a canonical block. -/
  | included (info : TransactionInfo)
  /-- A transaction of the pool, found when no canonical block has one of the hash searched for. -/
  | pooled (t : PoolTransaction)

/-- The object of a transaction that a lookup by hash finds.

`txpool.yaml`: `PendingTransactionInfo` is a transaction in the pool, not yet included in a block.

So a queued transaction has this object too. -/
def foundTransactionJson : FoundTransaction → Json
  | .included info => transactionInfoJson info
  | .pooled t => pendingTransactionJson t

namespace ChainView

/-- A transaction of a pool, with its sender at the fork of the head and its hash.

It fails when the signature names no sender or the transaction has no hash. -/
def poolTransaction (v : ChainView) (tx : Transaction) : Except String PoolTransaction := do
  -- The head fork stands for the fork of the next block, which differs only at a fork boundary.
  let sender ← (recoverSender v.head.fork tx).mapError fun _ =>
    "pool transaction: the sender is not recovered"
  let hash ← (transactionHash tx).mapError fun _ =>
    "pool transaction: cannot compute the transaction hash"
  return { sender, hash, tx }

/-- The split of a pool at the head: the next nonce of an account is its nonce after the head. -/
def poolSplitAtHead (v : ChainView) (pool : List PoolTransaction) : PoolSplit :=
  poolSplit pool fun a => (v.head.account a).nonce.toNat

/-- The transaction of a hash in a canonical block, else the first of the pool with that hash.

It reads the whole pool, so that transaction may be neither pending nor queued.

It fails as the lookup in the canonical blocks does. -/
def transactionByHashWithPool (v : ChainView) (pool : List PoolTransaction) (hash : Hash32) :
    Except RpcError (Option FoundTransaction) := do
  match ← v.transactionByHash hash with
  -- The method text: when a canonical block includes the transaction, the result names it.
  | some info => return some (.included info)
  -- The method text: otherwise the result is the transaction of the pool, or `null`.
  | none => return (pool.find? (·.hash == hash)).map .pooled

/-- The answer of a method that reads the pool, or none for any other method. -/
def dispatchPool (v : ChainView) (pool : List PoolTransaction) (method : String)
    (params : List Json) : Option (Except RpcError Json) :=
  match method with
  -- `pool.yaml`: the counts of the pending and the queued transactions, with no parameter.
  | "txpool_status" =>
    some (noParams params .null *> pure (poolStatusJson (v.poolSplitAtHead pool)))
  -- `pool.yaml`: the pending and the queued transactions, by sender and nonce.
  | "txpool_content" =>
    some (noParams params .null *> pure (poolContentJson (v.poolSplitAtHead pool)))
  -- `pool.yaml`: the pending and the queued transactions of the address, by nonce.
  | "txpool_contentFrom" => some <| oneParam params fun a => do
    let sender ← readParam (address "address") a
    return poolContentFromJson (v.poolSplitAtHead pool) sender
  -- The method text: the transaction of a canonical block, else of the pool, else `null`.
  | "eth_getTransactionByHash" => some <| oneParam params fun h => do
    let hash ← readParam (hash32 "transaction hash") h
    optionJson foundTransactionJson <$> v.transactionByHashWithPool pool hash
  | _ => none

/-- The response of the view to a request, with the methods that read a pool. -/
def answerPool (v : ChainView) (pool : List PoolTransaction) (r : Request) : Response :=
  { id := r.id,
    outcome := (v.dispatchPool pool r.method r.params).getD (v.dispatchMethod r.method r.params) }

/-- The response of the view to a request or a batch, with the methods that read a pool, as JSON.

The other methods read only the chain. -/
def servePool (v : ChainView) (pool : List PoolTransaction) (request : Except String Json) :
    Option Json :=
  serveWith (m := Id) (fun r => pure (v.answerPool pool r)) request

end ChainView

end EthLib.Execution.Rpc
