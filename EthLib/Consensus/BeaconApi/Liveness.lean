module

public import EthLib.Consensus.BeaconApi.Encoding

/-!
# `Consensus.BeaconApi.Liveness`

The answer of the Beacon API that reports whether validators were observed live in an epoch.

A node is free to detect liveness from any source, so its observation is its own matter.

So the caller gives the pairs of an epoch and a validator that the node observed live.

The [liveness] endpoint reads one epoch, and reports each requested validator against them.

The source marks these values best effort, never canonical, so a node may miss a live validator.

[liveness]: https://github.com/ethereum/beacon-APIs/blob/cd011c6125a6c06573a49da95e0737e54b96d0e1/apis/validator/liveness.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Lean

/-- Whether one validator was observed live in an epoch: its index, and the flag. -/
structure ValidatorLiveness where
  /-- The index of the validator. -/
  index : ValidatorIndex
  /-- Whether the node observed it live in the epoch. -/
  isLive : Bool
  deriving DecidableEq, Repr

/-- The JSON of a liveness entry, as the API writes it. -/
def ValidatorLiveness.toJson (entry : ValidatorLiveness) : Json :=
  -- The source: the index as its decimal text, and a boolean liveness flag.
  .mkObj [("index", .str (toString entry.index.toNat)), ("is_live", .bool entry.isLive)]

/-- The liveness of each requested validator in an epoch, against the observed pairs.

A validator is live when the epoch and its index are among the observed pairs.

The entries keep the order of the request, so a repeated index repeats its answer. -/
def livenessOf (observed : List (Epoch × ValidatorIndex)) (epoch : Epoch)
    (indices : List ValidatorIndex) : List ValidatorLiveness :=
  indices.map fun index => { index, isLive := observed.contains (epoch, index) }

/-- The response of the liveness endpoint.

The source requires at least one index, so an empty request gives code 400. -/
def livenessResponse (observed : List (Epoch × ValidatorIndex)) (epoch : Epoch)
    (indices : List ValidatorIndex) : Except ErrorMessage ApiEnvelope := do
  -- The source: the request body holds at least one index.
  if indices.isEmpty then
    throw { code := 400, message := "No validator index was requested" }
  -- The data is the array of the liveness of each requested validator.
  return { data := .arr ((livenessOf observed epoch indices).map ValidatorLiveness.toJson).toArray }

end EthLib.Consensus.BeaconApi
