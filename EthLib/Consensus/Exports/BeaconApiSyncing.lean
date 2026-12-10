module

public import EthLib.Consensus.BeaconApi.Syncing
public import EthLib.Consensus.Exports.BeaconApiDebug

/-!
# `Exports.BeaconApiSyncing`

A C-ABI export of the answer of the Beacon API that tells whether a beacon node is syncing.

It takes the store after the steps of a fork choice case.

The roots of the blocks whose payload is not yet verified are given as a list.

The caller gives the two flags that the node knows on its own: syncing and execution client offline.

A store without a head, its block or a clock gives the error with code 500.

An unknown name or fork, or an input that does not decode, has code 0.
-/

@[expose] public section

namespace EthLib.Consensus.Exports

open Lean Base
open EthLib.Exports (Result PyValue pyExport toResult)

/-- The JSON response of the syncing endpoint. -/
def apiSyncingOf (args : StoreCaseArgs (List Root × Bool × Bool × Option PyValue)) :
    Result PyValue := do
  let (name, fork, anchorState, anchorBlock, steps, verify, roots, isSyncing, elOffline,
    replacements) := args
  let ⟨_, fork, config, store⟩ ←
    storeOfCaseWith (name, fork, anchorState, anchorBlock, steps, verify) replacements
  let envelope ← toResult none
    (BeaconApi.syncingResponse config store (optimisticWithBlocks (fork := fork) store roots)
      isSyncing elOffline)
  return PyValue.ofJson envelope.toJson

/-- The JSON response of the syncing endpoint, as a `dict`.

The first arguments build the store as a fork choice case does.

Then come the roots not yet verified, the syncing flag and the offline flag.

Last come replacements of the configuration, or None. -/
@[export eth_consensus_api_syncing]
def apiSyncingExport (args : PyValue) : Result PyValue := pyExport apiSyncingOf args

end EthLib.Consensus.Exports
