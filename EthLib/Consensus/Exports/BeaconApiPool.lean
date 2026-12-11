module

public import EthLib.Consensus.BeaconApi.Pool
public import EthLib.Consensus.Exports.BeaconApiStateQueries

/-!
# `Exports.BeaconApiPool`

A C-ABI export of the answers of the Beacon API that list the objects of the operations pool.

The caller names the endpoint and gives the SSZ bytes of each object in the pool of the node.

The attestations endpoint takes a slot and a committee index.

The payload attestations endpoint takes a slot, and the other endpoints take neither.

Before Gloas, the payload attestations endpoint gives the error with code 400.

An unknown name, fork or endpoint has code 0.

So do a filter that the endpoint does not take, and an input that does not decode.

From PQ, the pools of exits, changes of credentials and payload attestations fail with code 0.

PQ removes those objects.
-/

@[expose] public section

namespace EthLib.Consensus.Exports

open Lean Base
open EthLib.Exports (Result PyValue pyExport rejectArgument toResult)

/-- The response of a GET pool endpoint, from the objects of the pool and the filters. -/
def poolResponseOf {preset : Preset} {fork : Fork} (endpoint : String) (items : List ByteArray)
    (slot : Option Slot) (committeeIndex : Option CommitteeIndex) :
    Result BeaconApi.ApiEnvelope := do
  -- An unknown endpoint fails first, whatever its filters.
  unless ["attestations", "payload_attestations", "attester_slashings", "proposer_slashings",
      "voluntary_exits", "bls_to_execution_changes"].contains endpoint do
    rejectArgument none s!"no pool endpoint is named {endpoint}"
  -- Only the attestations endpoint takes a committee index.
  if committeeIndex.isSome && endpoint != "attestations" then
    rejectArgument none s!"the {endpoint} endpoint takes no committee index"
  -- Only the two attestation endpoints take a slot.
  if slot.isSome && endpoint != "attestations" && endpoint != "payload_attestations" then
    rejectArgument none s!"the {endpoint} endpoint takes no slot"
  match endpoint with
  | "attestations" =>
    let pool ← items.mapM (decodeInput (Attestation preset fork))
    toResult none (BeaconApi.poolAttestationsResponse pool slot committeeIndex)
  | "payload_attestations" =>
    let pool ← items.mapM (decodeInput (PayloadAttestation preset))
    toResult none (BeaconApi.poolPayloadAttestationsResponse (fork := fork) pool slot)
  | "attester_slashings" =>
    let pool ← items.mapM (decodeInput (AttesterSlashing preset fork))
    toResult none (BeaconApi.poolAttesterSlashingsResponse pool)
  | "proposer_slashings" =>
    let pool ← items.mapM (decodeInput (ProposerSlashing fork))
    toResult none (BeaconApi.poolProposerSlashingsResponse pool)
  | "voluntary_exits" =>
    let pool ← items.mapM (decodeInput SignedVoluntaryExit)
    toResult none (BeaconApi.poolVoluntaryExitsResponse pool)
  | "bls_to_execution_changes" =>
    let pool ← items.mapM (decodeInput SignedBLSToExecutionChange)
    toResult none (BeaconApi.poolBlsToExecutionChangesResponse pool)
  | _ => rejectArgument none s!"no pool endpoint is named {endpoint}"

/-- The JSON response of a GET pool endpoint. -/
def apiPoolOf (args : String × String × String × List ByteArray × Option UInt64 ×
    Option UInt64) : Result PyValue := do
  let (name, fork, endpoint, items, slot, committeeIndex) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8 .pq
  -- PQ removes signed exits, changes of BLS credentials and aggregates of payload votes.
  if ["voluntary_exits", "bls_to_execution_changes", "payload_attestations"].contains endpoint then
    rejectRemovedAtPq fork s!"the endpoint {endpoint}"
  let envelope ← poolResponseOf (preset := preset) (fork := fork) endpoint items slot
    committeeIndex
  return PyValue.ofJson envelope.toJson

/-- The JSON response of a GET pool endpoint, as a `dict`.

The arguments are the preset, the fork and the name of the endpoint.

Then come the SSZ bytes of each object of the pool, the slot and the committee index.

A filter that is absent is None. -/
@[export eth_consensus_api_pool]
def apiPoolExport (args : PyValue) : Result PyValue := pyExport apiPoolOf args

end EthLib.Consensus.Exports
