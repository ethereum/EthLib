module

public import EthLib.Execution.Rpc.FilterChanges
public import EthLib.Execution.Rpc.TxPool

/-!
# `Execution.Rpc.Subscribe`

The methods `eth_subscribe` and `eth_unsubscribe` of the execution JSON-RPC API.

A node pushes notifications when its chain view or its pool changes.

Here they are the notifications between two chain views and two lists of pool arrivals.

The model has no transport: the source allows these methods only where a server can push.

Source: [`subscribe.yaml`][subscribe] at commit `074c220` of execution-apis.

[subscribe]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/subscribe.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base (Hash32)
open EthLib.Serialization.JsonRpc

/-- What a subscription watches: one of the four kinds of the source, with its argument. -/
inductive SubscriptionKind where
  /-- The headers of the blocks that enter the canonical chain. -/
  | newHeads
  /-- The logs of a filter, with those of the blocks that leave the chain marked removed. -/
  | logs (filter : Filter)
  /-- The transactions that enter the pool, as hashes or as full objects. -/
  | newPendingTransactions (full : Bool)
  /-- The receipts of each block that enters, kept to the given transaction hashes, if any. -/
  | transactionReceipts (hashes : Option (List Hash32))

/-- The argument of `transactionReceipts`: an object with only the optional transaction hashes. -/
def receiptsFilterOfJson (j : Json) : Read (Option (List Hash32)) := do
  onlyKeys "transaction receipts filter" ["transactionHashes"] j
  -- `subscribe.yaml`: the hashes are an array, so the value `null` is invalid.
  let fs ← members "transaction receipts filter" j
  match fs.lookup "transactionHashes" with
  | none => pure none
  | some hs => some <$> array "transactionHashes" (hash32 "transaction hash") hs

/-- The kind of a subscription from the parameters of `eth_subscribe`.

A kind without an argument rejects a second parameter, and `logs` needs its filter. -/
def subscriptionKind (params : List Json) : Except RpcError SubscriptionKind :=
  match params with
  -- `subscribe.yaml`: `newHeads` takes no second parameter.
  | [.str "newHeads"] => .ok .newHeads
  -- `subscribe.yaml`: `logs` takes the filter that `eth_getLogs` accepts.
  | [.str "logs", f] => .logs <$> ChainView.readParam filterOfJson f
  -- `subscribe.yaml`: a hash by default, or the full object with the flag `true`.
  | [.str "newPendingTransactions"] => .ok (.newPendingTransactions false)
  | [.str "newPendingTransactions", b] =>
    .newPendingTransactions <$> ChainView.readParam (bool "full transactions") b
  -- `subscribe.yaml`: all the receipts, or those of the given hashes.
  | [.str "transactionReceipts"] => .ok (.transactionReceipts none)
  | [.str "transactionReceipts", f] =>
    .transactionReceipts <$> ChainView.readParam receiptsFilterOfJson f
  | [] => .error (RpcError.invalidParams "missing parameter")
  -- The source marks the filter as optional, but does not say what `logs` means without one.
  --
  -- EthLib asks for it.
  --
  -- The empty filter `{}` matches every log.
  | [.str "logs"] => .error (RpcError.invalidParams "logs: missing filter")
  | _ => .error (RpcError.invalidParams "not a subscription kind with its argument")

/-- The arrivals after as many as an earlier list holds, in order.

They are the transactions that arrived since, when the earlier list is a prefix of the new one. -/
def freshTransactions (old new : List PoolTransaction) : List PoolTransaction :=
  -- As for the filters of pending transactions, the arrivals only grow; the export checks it.
  --
  -- An arrival stays in the list after it leaves the pool, so it is still sent once.
  new.drop old.length

/-- The data of the notifications of a subscription between two views and two arrival lists.

Each element is the `result` of one notification. -/
def SubscriptionKind.notifications (k : SubscriptionKind) (old new : ChainView)
    (oldArrivals newArrivals : List PoolTransaction) : Except RpcError (List Json) :=
  match k with
  -- `subscribe.yaml`: the header of each block that enters the canonical chain, in order.
  --
  -- A head that moves back to an ancestor brings no block in, so it sends nothing.
  | .newHeads => .ok ((old.enteredBlocks new).map ChainView.headerObject)
  -- `subscribe.yaml`: removed logs come with `removed: true`, here before the added ones.
  | .logs f => (·.map fun c => logInfoJson c.removed c.log) <$> f.changes old new
  -- `subscribe.yaml`: the hash of each transaction that enters the pool, or its object.
  --
  -- The source says only "a full transaction object".
  --
  -- EthLib writes the object `PendingTransactionInfo` of `txpool.yaml`, with null block fields.
  --
  -- A pool transaction carries its sender and hash, so this kind never fails.
  | .newPendingTransactions full => .ok <| (freshTransactions oldArrivals newArrivals).map fun t =>
      if full then pendingTransactionJson t else hash32Json t.hash
  -- `subscribe.yaml`: the receipts of the latest imported block.
  --
  -- The source does not say what a change of several blocks sends.
  --
  -- EthLib sends the receipts of each block that enters.
  | .transactionReceipts hashes => do
    let each ← (old.enteredBlocks new).mapM fun r => do
      let infos ← r.receiptInfos new.config
      -- Only the receipts of the given hashes, when there are any.
      --
      -- The source does not say what an empty list keeps.
      --
      -- EthLib reads it as no filter.
      return match hashes with
        | some hs@(_ :: _) => infos.filter (hs.contains ·.transactionHash)
        | _ => infos
    -- A block with no receipt to push sends no notification, a choice of EthLib.
    return (each.filter (!·.isEmpty)).map (listJson receiptInfoJson)

/-- The notification of a subscription: method `eth_subscription`, without a request `id`. -/
def subscriptionNotification (id : Nat) (result : Json) : Json :=
  Json.mkObj [("jsonrpc", "2.0"), ("method", "eth_subscription"),
    ("params", Json.mkObj [("subscription", quantityJson id), ("result", result)])]

/-- The subscriptions of a node, by identifier, and the next identifier. -/
structure SubscriptionTable where
  /-- The identifier of the next subscription. -/
  nextId : Nat := 0
  /-- The active subscriptions, the latest first. -/
  active : List (Nat × SubscriptionKind) := []

namespace SubscriptionTable

/-- The table with a new subscription, and its identifier.

The identifiers count from 0.

The source asks only for a `uint`. -/
def subscribe (s : SubscriptionTable) (k : SubscriptionKind) : Nat × SubscriptionTable :=
  (s.nextId, { nextId := s.nextId + 1, active := (s.nextId, k) :: s.active })

/-- The identifier that `eth_unsubscribe` takes, its only parameter. -/
def readId (params : List Json) : Except RpcError Nat := do
  ChainView.readParam (uint "subscription identifier") (← ChainView.oneParam params pure)

/-- The active subscription of an identifier. -/
def find (s : SubscriptionTable) (id : Nat) : Option SubscriptionKind :=
  s.active.lookup id

/-- The table without a subscription, and whether it was active. -/
def unsubscribe (s : SubscriptionTable) (id : Nat) : Bool × SubscriptionTable :=
  ((s.find id).isSome, { s with active := s.active.filter (·.1 != id) })

/-- The notification objects of the table between two views and two arrival lists.

The oldest subscription notifies first, and each one in the order of its events.

One subscription that fails makes the whole call fail. -/
def notifications (s : SubscriptionTable) (old new : ChainView)
    (oldArrivals newArrivals : List PoolTransaction) : Except RpcError (List Json) := do
  let each ← s.active.reverse.mapM fun (id, k) => do
    return (← k.notifications old new oldArrivals newArrivals).map (subscriptionNotification id)
  return each.flatten

/-- The answer of a subscription method, with the table after it, or none for another method.

A method that fails leaves the table as it was. -/
def dispatch (s : SubscriptionTable) (method : String) (params : List Json) :
    Option (Except RpcError Json × SubscriptionTable) :=
  match method with
  -- `subscribe.yaml`: a new subscription, and its identifier.
  | "eth_subscribe" => some <|
    match subscriptionKind params with
    | .ok k => let (id, s') := s.subscribe k; (.ok (quantityJson id), s')
    | .error e => (.error e, s)
  -- `subscribe.yaml`: cancel a subscription, with success when it was active.
  | "eth_unsubscribe" => some <|
    match readId params with
    | .ok id => let (found, s') := s.unsubscribe id; (.ok (.bool found), s')
    | .error e => (.error e, s)
  | _ => none

/-- The response of a node with subscriptions to a request, with the table after it.

Any other method is answered by the chain view. -/
def answer (s : SubscriptionTable) (v : ChainView) (r : Request) :
    Response × SubscriptionTable :=
  let (outcome, s') := (s.dispatch r.method r.params).getD (v.dispatchMethod r.method r.params, s)
  ({ id := r.id, outcome }, s')

/-- The response of a node with subscriptions to a request or a batch, with the table after it. -/
def serve (s : SubscriptionTable) (v : ChainView) (request : Except String Json) :
    Option Json × SubscriptionTable :=
  (ChainView.serveWith (m := StateM SubscriptionTable)
    (fun r => modifyGet fun (s : SubscriptionTable) => s.answer v r) request).run s

end SubscriptionTable

end EthLib.Execution.Rpc
