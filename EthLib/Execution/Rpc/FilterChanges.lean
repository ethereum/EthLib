module

public import EthLib.Execution.Rpc.Methods

/-!
# `Execution.Rpc.FilterChanges`

The filters that a node keeps between calls, and what a poll reports after a reorg.

A poll reports the logs of the blocks that left the canonical chain as removed.

Then it reports those of the blocks that entered it.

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

/-- Whether a filter reads a block that enters or leaves the canonical chain.

A tag bound leaves its side of the range open, EthLib's choice. -/
def reads (f : Filter) (r : BlockRecord) : Bool :=
  match f.blocks with
  -- A hash filter reads the block of its hash.
  | .hash h => r.hash == h
  -- A range filter reads a block between its numeric bounds.
  --
  -- The source says nothing of the range of a filter that is polled.
  | .range fromBlock toBlock =>
    (match fromBlock with
      | some (.number n) => n ≤ r.block.header.number
      | _ => true) &&
    (match toBlock with
      | some (.number n) => r.block.header.number ≤ n
      | _ => true)

/-- The logs that a filter reports between two views: the removed ones, then the added ones.

Each group comes in the order of the blocks, then of the logs in each block.

The source does not order them; EthLib follows the order of the logs of a range. -/
def changes (f : Filter) (old new : ChainView) : Except RpcError (List LogChange) := do
  -- `subscribe.yaml`: the logs of the blocks that left come with `removed: true`.
  let removed ← old.matchingLogs f ((old.leftBlocks new).filter f.reads)
  -- The logs of the blocks that entered come as logs of the chain.
  let added ← new.matchingLogs f ((old.enteredBlocks new).filter f.reads)
  return removed.map (⟨·, true⟩) ++ added.map (⟨·, false⟩)

end Filter

/-- What an installed filter watches: logs, new blocks, or new pending transactions. -/
inductive FilterKind where
  /-- The logs that a log filter selects. -/
  | logs (f : Filter)
  /-- The hashes of the blocks that enter the canonical chain. -/
  | blocks
  /-- The hashes of the transactions that enter the pool of the node. -/
  | transactions

/-- A filter that a node keeps, with what it saw at its last poll. -/
structure InstalledFilter where
  /-- What the filter watches. -/
  kind : FilterKind
  /-- The chain view at the last poll, or at the install. -/
  seen : ChainView
  /-- The hashes of the pool at the last poll, or at the install. -/
  seenPool : List Hash32

/-- What an installed filter reports at a view and pool: the changes since its last poll. -/
def InstalledFilter.report (g : InstalledFilter) (v : ChainView) (pool : List Hash32) :
    Except RpcError Json :=
  match g.kind with
  -- `filter.yaml`: the logs since the last poll, removed ones included.
  | .logs f => listJson logChangeJson <$> f.changes g.seen v
  -- `filter.yaml`: the hashes of the blocks since the last poll.
  | .blocks => pure (listJson hash32Json ((g.seen.enteredBlocks v).map (·.hash)))
  -- `filter.yaml`: the hashes of the transactions since the last poll.
  | .transactions => pure (listJson hash32Json (pool.filter (· ∉ g.seenPool)))

/-- The filters that a node keeps between calls, by identifier. -/
structure Filters where
  /-- The identifier of the next filter. -/
  next : Nat := 0
  /-- The installed filters, with their identifiers. -/
  installed : List (Nat × InstalledFilter) := []

namespace Filters

/-- The filter of an identifier, if it is installed. -/
def find (s : Filters) (id : Nat) : Option InstalledFilter :=
  s.installed.lookup id

/-- Installs a filter at the current view and pool, and returns its identifier. -/
def install (s : Filters) (kind : FilterKind) (v : ChainView) (pool : List Hash32) :
    Nat × Filters :=
  -- The identifier is fresh: it is above every identifier that the node gave.
  (s.next, { next := s.next + 1, installed := (s.next, ⟨kind, v, pool⟩) :: s.installed })

/-- Removes a filter, and returns whether it was installed. -/
def uninstall (s : Filters) (id : Nat) : Bool × Filters :=
  ((s.find id).isSome, { s with installed := s.installed.filter (·.1 != id) })

/-- The error of an identifier that names no installed filter.

The source gives no code, and EthLib takes that of a resource not found. -/
def unknownFilter : RpcError :=
  ChainView.unknownResourceError "filter"

/-- The changes since the last poll of a filter, as `eth_getFilterChanges` returns them.

The filter then records the current view and pool. -/
def changes (s : Filters) (id : Nat) (v : ChainView) (pool : List Hash32) :
    Except RpcError (Json × Filters) := do
  let some g := s.find id | throw unknownFilter
  let result ← g.report v pool
  -- The next poll reports what changes after this one.
  let installed := s.installed.map fun (i, g) =>
    if i = id then (i, { g with seen := v, seenPool := pool }) else (i, g)
  return (result, { s with installed })

/-- The logs that a log filter selects at the current view, as `eth_getFilterLogs` returns them.

A block or pending-transaction filter has no logs, so its identifier gets the error of no filter. -/
def logs (s : Filters) (id : Nat) (v : ChainView) : Except RpcError (List LogInfo) :=
  match s.find id with
  -- `filter.yaml`: the logs that `eth_getLogs` returns for the same filter.
  | some ⟨.logs f, _, _⟩ => v.getLogs f
  | _ => .error unknownFilter

/-- The one parameter of a method, or the error of a missing or extra parameter. -/
def param (params : List Json) : Except RpcError Json :=
  ChainView.oneParam params pure

/-- The identifier of a filter, a `uint`, from the one parameter of a method. -/
def readId (params : List Json) : Except RpcError Nat := do
  ChainView.readParam (uint "filter identifier") (← param params)

/-- The answer of a filter method, with the filters after it, or none for another method.

The pool of the node is an input, as its contents are the node's own choice.

A method that fails leaves the filters as they were. -/
def dispatch (s : Filters) (v : ChainView) (pool : List Hash32) (method : String)
    (params : List Json) : Option (Except RpcError Json × Filters) :=
  -- A method that installs a filter returns its identifier.
  let installing (kind : Except RpcError FilterKind) : Except RpcError Json × Filters :=
    match kind with
    | .ok k => let (id, s') := s.install k v pool; (.ok (quantityJson id), s')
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
    match readId params >>= fun id => s.changes id v pool with
    | .ok (result, s') => (.ok result, s')
    | .error e => (.error e, s)
  | "eth_getFilterLogs" =>
    some ((do listJson (logInfoJson false) <$> s.logs (← readId params) v), s)
  | _ => none

/-- The answer of a request to a node that keeps filters, with the filters after it.

A filter method reads and updates the filters; any other method is answered by the chain view. -/
def answer (s : Filters) (v : ChainView) (pool : List Hash32) (method : String)
    (params : List Json) : Except RpcError Json × Filters :=
  (s.dispatch v pool method params).getD (v.dispatchMethod method params, s)

end Filters

end EthLib.Execution.Rpc
