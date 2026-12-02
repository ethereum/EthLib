module

public import EthLib.Consensus.BeaconApi.Liveness
public import EthLib.Consensus.Exports.BeaconApiStateQueries

/-!
# `Exports.BeaconApiLiveness`

A C-ABI export of the answer of the Beacon API that reports validator liveness.

The node gives the pairs of an epoch and a validator that it observed live.

The JSON answer reports each requested validator against those pairs, in the order of the request.

An empty request gives code 400, as the source asks for at least one index.
-/

@[expose] public section

namespace EthLib.Consensus.Exports

open Lean Base
open EthLib.Exports (Result PyValue pyExport toResult)

/-- The JSON response of the liveness endpoint. -/
def apiLivenessOf (args : List (UInt64 × UInt64) × UInt64 × List UInt64) : Result PyValue := do
  let (observed, epoch, indices) := args
  let envelope ← toResult none (BeaconApi.livenessResponse observed epoch indices)
  return PyValue.ofJson envelope.toJson

/-- The JSON response of the liveness endpoint, as a `dict`.

The arguments are the pairs of an epoch and a validator observed live, the epoch and the indices. -/
@[export eth_consensus_api_liveness]
def apiLivenessExport (args : PyValue) : Result PyValue := pyExport apiLivenessOf args

end EthLib.Consensus.Exports
