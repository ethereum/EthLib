module

public import EthLib.Consensus.BeaconApi.StateQueries

/-!
# `Consensus.BeaconApi.Pool`

The answers of the Beacon API that list the objects in the operations pool of a node.

Each GET pool endpoint lists the objects that the node knows but that no block may yet include.

Which objects a node keeps in its pool is its own matter, so the caller gives them.

The [attestations endpoint] filters on a slot and a committee index.

The [payload attestations endpoint], from Gloas, filters on a slot.

The endpoints of [attester slashings] and [proposer slashings] take no filter.

Nor do the endpoints of [voluntary exits] and [credential changes], so each lists its whole pool.

SOUNDNESS.md records how this module reads the points that the source leaves open.

[attestations endpoint]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/beacon/pool/attestations.v2.yaml#L1-L56
[payload attestations endpoint]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/beacon/pool/payload_attestations.yaml#L1-L47
[attester slashings]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/beacon/pool/attester_slashings.v2.yaml#L1-L36
[proposer slashings]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/beacon/pool/proposer_slashings.yaml#L1-L22
[voluntary exits]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/beacon/pool/voluntary_exits.yaml#L1-L22
[credential changes]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/beacon/pool/bls_to_execution_changes.yaml#L1-L22
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Lean Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- The JSON array of a list of objects, or the error with code 500. -/
def poolJson {α : Type} [SszType α] [ApiSpelling α] (items : List α) :
    Except ErrorMessage Json := do
  -- An object without JSON gives code 500.
  return .arr (← items.mapM apiJsonOr500).toArray

/-! ## Attestations -/

/-- The indices of the committees that an attestation names.

Before Electra, the one index of its data.

From Electra, the index of each committee whose bit is set, in increasing order. -/
def attestationCommittees (attestation : Attestation preset fork) : List CommitteeIndex :=
  -- From Electra the data holds index 0, and the committee bits name the committees.
  --
  -- From Gloas the index of the data signals the payload, so it names no committee either.
  if electra : .pectra ≤ fork then getCommitteeIndices (attestation.committeeBits electra)
  else [attestation.data.index]

/-- Whether an attestation of the pool matches the filters that are present. -/
def poolAttestationMatches (slot : Option Slot) (committeeIndex : Option CommitteeIndex)
    (attestation : Attestation preset fork) : Bool :=
  -- The slot filter: the slot of the data.
  slot.all (· == attestation.data.slot) &&
    -- The committee filter: EthLib's choice, one of the committees that the attestation names.
    committeeIndex.all (attestationCommittees attestation).contains

/-- The attestations of the pool that match the filters, in the order of the pool. -/
def selectPoolAttestations (pool : List (Attestation preset fork)) (slot : Option Slot)
    (committeeIndex : Option CommitteeIndex) : List (Attestation preset fork) :=
  -- The source: an absent filter keeps every attestation.
  pool.filter (poolAttestationMatches slot committeeIndex)

/-- The response of the attestations endpoint, from the attestations of the pool. -/
def poolAttestationsResponse (pool : List (Attestation preset fork)) (slot : Option Slot)
    (committeeIndex : Option CommitteeIndex) : Except ErrorMessage ApiEnvelope := do
  -- The source: the version of the fork, and the array of the matching attestations as data.
  return { version := fork.consensusVersion?,
           data := ← poolJson (selectPoolAttestations pool slot committeeIndex) }

/-! ## Payload attestations -/

/-- The payload attestations of the pool that match the slot filter, in pool order.

With no filter, every one of them. -/
def selectPoolPayloadAttestations (pool : List (PayloadAttestation preset))
    (slot : Option Slot) : List (PayloadAttestation preset) :=
  -- The slot filter: the slot of the data.
  pool.filter fun attestation => slot.all (· == attestation.data.slot)

/-- From Gloas: the response of the payload attestations endpoint, from the pool.

Before Gloas the response is an error with code 400. -/
def poolPayloadAttestationsResponse (pool : List (PayloadAttestation preset))
    (slot : Option Slot) : Except ErrorMessage ApiEnvelope :=
  if .glamsterdam ≤ fork then do
    -- The source: the version of the fork, and the array of the matching attestations as data.
    --
    -- The source also gives an SSZ body, which EthLib does not model.
    return { version := fork.consensusVersion?,
             data := ← poolJson (selectPoolPayloadAttestations pool slot) }
  -- The source names only the version gloas, and no error for an earlier fork.
  --
  -- EthLib's choice: code 400.
  else .error (beforeForkError "payload attestations" .glamsterdam)

/-! ## Slashings, exits and credential changes -/

/-- The response of the attester slashings endpoint: every slashing of the pool, in order. -/
def poolAttesterSlashingsResponse (pool : List (AttesterSlashing preset fork)) :
    Except ErrorMessage ApiEnvelope := do
  -- The source: the version of the fork, and the array of the slashings as data.
  return { version := fork.consensusVersion?, data := ← poolJson pool }

/-- The response of the proposer slashings endpoint: every slashing of the pool, in order. -/
def poolProposerSlashingsResponse (pool : List (ProposerSlashing fork)) :
    Except ErrorMessage ApiEnvelope := do
  -- The source: the array of the slashings as data, with no version.
  return { data := ← poolJson pool }

/-- The response of the voluntary exits endpoint: every exit of the pool, in order. -/
def poolVoluntaryExitsResponse (pool : List SignedVoluntaryExit) :
    Except ErrorMessage ApiEnvelope := do
  -- The source: the array of the exits as data, with no version.
  return { data := ← poolJson pool }

/-- The response of the credential changes endpoint: every change of the pool, in order. -/
def poolBlsToExecutionChangesResponse (pool : List SignedBLSToExecutionChange) :
    Except ErrorMessage ApiEnvelope := do
  -- The source: the array of the changes as data, with no version.
  --
  -- The source names no error before Capella, so the answer lists what the caller gives.
  return { data := ← poolJson pool }

end EthLib.Consensus.BeaconApi
