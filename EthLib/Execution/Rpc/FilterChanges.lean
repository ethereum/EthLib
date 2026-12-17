module

public import EthLib.Execution.Rpc.Methods

/-!
# `Execution.Rpc.FilterChanges`

The filters that a node keeps between calls, and what a poll reports after a reorg.

A poll compares the view of the last poll with the current one, and reports their difference.

The logs of the blocks that left the canonical chain come as removed, then those that entered.

A node that holds the filters answers its other methods from the chain view alone.

The source says the flag of a removed log for a subscription, and EthLib applies it to a poll.

Sources, at commit `074c220` of execution-apis:

- [`filter.yaml`][filter]: the six filter methods, and the changes since the last poll
- [`subscribe.yaml`][subscribe]: a log that a reorg removes comes with `removed: true`

[filter]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/filter.yaml
[subscribe]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/subscribe.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base (Hash32)
open EthLib.Serialization.JsonRpc

namespace ChainView

/-- The canonical blocks of a view that a later view took off its canonical chain, in order.

A block below the lowest block of the later view is pruned there, not taken off. -/
def leftBlocks (old new : ChainView) : List BlockRecord :=
  old.canonical.filter fun r =>
    -- The later view still holds blocks at this height.
    new.lowest.block.header.number ≤ r.block.header.number &&
    -- No canonical block of the later view has this hash.
    (new.canonicalByHash r.hash).isNone

/-- The canonical blocks of a later view that an earlier view did not have, in order. -/
def enteredBlocks (old new : ChainView) : List BlockRecord :=
  -- The blocks that left, with the two views swapped.
  new.leftBlocks old

end ChainView

/-- A log that a poll reports, with whether a reorg removed it. -/
structure LogChange where
  /-- The log, with its place in its block. -/
  log : LogInfo
  /-- Whether its block left the canonical chain. -/
  removed : Bool

/-- The object of a reported log as JSON. -/
def logChangeJson (c : LogChange) : Json :=
  logInfoJson c.removed c.log

namespace Filter

/-- The number that a bound of a polled range fixes at a view, if any.

A number fixes itself, and `earliest` the lowest block of the view.

Any other tag, and an omitted bound, moves with the chain, so it leaves its side open. -/
def pollBound (v : ChainView) : Option BlockParam → Option Nat
  | some (.number n) => some n
  | some (.tag .earliest) => some v.lowest.block.header.number
  | _ => none

/-- Whether a filter reads a block that enters or leaves the canonical chain, at the current view.

The source says nothing of the blocks of a polled filter, so this is EthLib's choice. -/
def reads (f : Filter) (v : ChainView) (r : BlockRecord) : Bool :=
  match f.blocks with
  -- A hash filter reads the block of its hash only.
  | .hash h => r.hash == h
  -- A range filter reads a block between the bounds that it fixes.
  | .range fromBlock toBlock =>
    (pollBound v fromBlock).all (· ≤ r.block.header.number) &&
    (pollBound v toBlock).all (r.block.header.number ≤ ·)

/-- The logs that a filter reports between two views: the removed ones, then the added ones.

Each group comes in the order of the blocks, then of the logs in each block.

The source does not order them; EthLib follows the order of the logs of a range.

A block that entered and left between the two views is in neither, so its logs are not reported.

A consumer that undoes the removed logs and applies the added ones still reaches the new chain. -/
def changes (f : Filter) (old new : ChainView) : Except RpcError (List LogChange) := do
  -- `subscribe.yaml`: the logs of the blocks that left come with `removed: true`.
  --
  -- The source says so of a subscription, and EthLib applies it to a poll too.
  let removed ← old.matchingLogs f ((old.leftBlocks new).filter (f.reads new))
  -- The logs of the blocks that entered come as logs of the chain.
  let added ← new.matchingLogs f ((old.enteredBlocks new).filter (f.reads new))
  return removed.map (⟨·, true⟩) ++ added.map (⟨·, false⟩)

end Filter

/-- What an installed filter watches: logs, new blocks, or new pending transactions. -/
inductive FilterKind where
  /-- The logs that a log filter selects. -/
  | logs (f : Filter)
  /-- The hashes of the blocks that enter the canonical chain. -/
  | blocks
  /-- The hashes of the transactions that arrive in the pool of the node. -/
  | transactions

/-- A filter that a node keeps, with what it saw at its last poll.

The arrivals of a node are the hashes of the transactions that entered its pool, in order.

The node only appends to them, and their contents are its own choice, so they are an input. -/
structure InstalledFilter where
  /-- What the filter watches. -/
  kind : FilterKind
  /-- The chain view at the last poll, or at the install. -/
  seen : ChainView
  /-- The number of arrivals at the last poll, or at the install. -/
  seenArrivals : Nat

/-- What an installed filter reports at a view and arrivals: the changes since its last poll. -/
def InstalledFilter.report (g : InstalledFilter) (v : ChainView) (arrivals : List Hash32) :
    Except RpcError Json :=
  match g.kind with
  -- `filter.yaml`: the logs since the last poll, removed ones included, EthLib's reading.
  | .logs f => listJson logChangeJson <$> f.changes g.seen v
  -- `filter.yaml`: the hashes of the blocks since the last poll, those that entered the chain.
  | .blocks => pure (listJson hash32Json ((g.seen.enteredBlocks v).map (·.hash)))
  -- `filter.yaml`: the hashes of the transactions that arrived since the last poll.
  --
  -- That includes a transaction that left the pool again before this poll.
  | .transactions => pure (listJson hash32Json (arrivals.drop g.seenArrivals))

/-- The filters that a node keeps between calls, by identifier.

A filter stays until it is uninstalled: the source gives no expiry. -/
structure Filters where
  /-- The identifier of the next filter. -/
  next : Nat := 0
  /-- The installed filters, with their identifiers. -/
  installed : List (Nat × InstalledFilter) := []

namespace Filters

/-- The filter of an identifier, if it is installed. -/
def find (s : Filters) (id : Nat) : Option InstalledFilter :=
  s.installed.lookup id

/-- Installs a filter at the current view and arrivals, and returns its identifier.

The install reads only the JSON of a log filter; the errors of its range come with its logs. -/
def install (s : Filters) (kind : FilterKind) (v : ChainView) (arrivals : List Hash32) :
    Nat × Filters :=
  -- The identifier is fresh: it is above every identifier that the node gave.
  (s.next,
    { next := s.next + 1, installed := (s.next, ⟨kind, v, arrivals.length⟩) :: s.installed })

/-- Removes a filter, and returns whether it was installed. -/
def uninstall (s : Filters) (id : Nat) : Bool × Filters :=
  ((s.find id).isSome, { s with installed := s.installed.filter (·.1 != id) })

/-- The error of an identifier that names no installed filter.

The source gives no code, and EthLib takes that of a resource not found. -/
def unknownFilter : RpcError :=
  ChainView.unknownResourceError "filter"

/-- The changes since the last poll of a filter, as `eth_getFilterChanges` returns them.

The filter then records the current view and arrivals. -/
def changes (s : Filters) (id : Nat) (v : ChainView) (arrivals : List Hash32) :
    Except RpcError (Json × Filters) := do
  let some g := s.find id | throw unknownFilter
  let result ← g.report v arrivals
  -- The next poll reports what changes after this one.
  let installed := s.installed.map fun (i, g) =>
    if i = id then (i, { g with seen := v, seenArrivals := arrivals.length }) else (i, g)
  return (result, { s with installed })

/-- The logs that a log filter selects at the current view, as `eth_getFilterLogs` returns them.

A block or pending-transaction filter has no logs, so its identifier gets the error of no filter. -/
def logs (s : Filters) (id : Nat) (v : ChainView) : Except RpcError (List LogInfo) :=
  match s.find id with
  -- EthLib's reading of `filter.yaml`: the logs that `eth_getLogs` returns for the same filter.
  --
  -- So its tags resolve at this call, and its errors are those of that method.
  | some ⟨.logs f, _, _⟩ => v.getLogs f
  | _ => .error unknownFilter

/-- The one parameter of a method, or the error of a missing or extra parameter. -/
def param (params : List Json) : Except RpcError Json :=
  ChainView.oneParam params pure

/-- The identifier of a filter, a `uint`, from the one parameter of a method. -/
def readId (params : List Json) : Except RpcError Nat := do
  ChainView.readParam (uint "filter identifier") (← param params)

/-- The answer of a filter method, with the filters after it, or none for another method.

The arrivals of the pool of the node are an input, as their contents are the node's own choice.

A method that fails leaves the filters as they were. -/
def dispatch (s : Filters) (v : ChainView) (arrivals : List Hash32) (method : String)
    (params : List Json) : Option (Except RpcError Json × Filters) :=
  -- A method that installs a filter returns its identifier.
  let installing (kind : Except RpcError FilterKind) : Except RpcError Json × Filters :=
    match kind with
    | .ok k => let (id, s') := s.install k v arrivals; (.ok (quantityJson id), s')
    | .error e => (.error e, s)
  match method with
  | "eth_newFilter" =>
    some (installing (do FilterKind.logs <$> ChainView.readParam filterOfJson (← param params)))
  | "eth_newBlockFilter" => some (installing (ChainView.noParams params .null *> pure .blocks))
  | "eth_newPendingTransactionFilter" =>
    some (installing (ChainView.noParams params .null *> pure .transactions))
  | "eth_uninstallFilter" => some <|
    match readId params with
    | .ok id => let (found, s') := s.uninstall id; (.ok (.bool found), s')
    | .error e => (.error e, s)
  | "eth_getFilterChanges" => some <|
    match readId params >>= fun id => s.changes id v arrivals with
    | .ok (result, s') => (.ok result, s')
    | .error e => (.error e, s)
  | "eth_getFilterLogs" =>
    some ((do listJson (logInfoJson false) <$> s.logs (← readId params) v), s)
  | _ => none

/-- The answer of a request to a node that keeps filters, with the filters after it.

A filter method reads and updates the filters; any other method is answered by the chain view. -/
def answer (s : Filters) (v : ChainView) (arrivals : List Hash32) (method : String)
    (params : List Json) : Except RpcError Json × Filters :=
  (s.dispatch v arrivals method params).getD (v.dispatchMethod method params, s)

end Filters

end EthLib.Execution.Rpc
