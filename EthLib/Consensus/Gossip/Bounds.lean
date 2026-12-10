module

public import EthLib.Consensus.Containers.Bid
public import EthLib.Consensus.DataAvailability.Blob
public import EthLib.Consensus.DataAvailability.Column
public import EthLib.Consensus.Containers.Block
public import EthLib.Consensus.Containers.InclusionList
public import EthLib.Consensus.Containers.PayloadAttestation
public import EthLib.Consensus.Containers.ProposerPreferences
public import EthLib.Consensus.Gossip.Topics
public import EthLib.Consensus.LightClient.Containers
public import EthLib.Networking.ReqResp.Bounds

/-!
# `Consensus.Gossip.Bounds`

The SSZ type of the message of each gossip topic, and the bound on the length of its payload.

The fork is that of the fork digest of the topic.

A topic that the configuration does not list at the fork has no type.

- Blocks, aggregates, attester slashings and light client updates take their type at the fork.
- An attestation subnet carries an `Attestation` before Electra, a `SingleAttestation` from it.
- Data column sidecars, bids and payload envelopes take their type at the fork.
- Every other topic carries one type at every fork that has it.

A gossip payload has no smallest length, so only a largest length bounds it.

The largest size of a type follows from the limits of its lists, progressive ones included.

Two topics have a size limit of their own as well.

- From Gloas, data column sidecars, with a limit that follows from the largest blob limit.
- From Heze, inclusion lists, with a preset limit.

The bound is the largest size of the type, or the size limit of the topic if that is lower.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The SSZ type of the message of a topic, whatever the fork lists. -/
def GossipTopic.messageDesc (preset : Preset) (fork : Fork) : GossipTopic → Desc
  | .beaconBlock => SszType.desc (SignedBeaconBlock preset fork)
  | .beaconAggregateAndProof => SszType.desc (SignedAggregateAndProof preset fork)
  | .beaconAttestation _ =>
    if .pectra ≤ fork then SszType.desc SingleAttestation
    else SszType.desc (Attestation preset fork)
  | .voluntaryExit => SszType.desc SignedVoluntaryExit
  | .proposerSlashing => SszType.desc ProposerSlashing
  | .attesterSlashing => SszType.desc (AttesterSlashing preset fork)
  | .syncCommitteeContributionAndProof => SszType.desc (SignedContributionAndProof preset)
  | .syncCommittee _ => SszType.desc SyncCommitteeMessage
  | .lightClientFinalityUpdate => SszType.desc (LightClientFinalityUpdate preset fork)
  | .lightClientOptimisticUpdate => SszType.desc (LightClientOptimisticUpdate preset fork)
  | .blsToExecutionChange => SszType.desc SignedBLSToExecutionChange
  | .blobSidecar _ => SszType.desc (BlobSidecar preset)
  | .dataColumnSidecar _ => SszType.desc (DataColumnSidecar preset fork)
  | .executionPayloadBid => SszType.desc (SignedExecutionPayloadBid preset fork)
  | .executionPayload => SszType.desc (SignedExecutionPayloadEnvelope preset fork)
  | .payloadAttestationMessage => SszType.desc PayloadAttestationMessage
  | .proposerPreferences => SszType.desc SignedProposerPreferences
  | .inclusionList => SszType.desc (SignedInclusionList preset)

/-- The SSZ type of the message of a topic at a fork, if the fork lists the topic. -/
def topicMessageDesc (preset : Preset) (config : Config) (fork : Fork) (topic : GossipTopic) :
    Option Desc :=
  if topic ∈ config.gossipTopics fork then some (topic.messageDesc preset fork) else none

/-- The size limit that the networking specification sets on the message of a topic at a fork.

Data column sidecars have one from Gloas, and inclusion lists from Heze.

The limit of a data column sidecar follows from the largest blob limit of the configuration.

The blob schedule keeps a column far below the limits of its lists, so this limit is lower. -/
def GossipTopic.sizeLimit (preset : Preset) (config : Config) (fork : Fork) :
    GossipTopic → Option UInt64
  | .dataColumnSidecar _ =>
    if .glamsterdam ≤ fork then some (computeMaxDataColumnSidecarSize preset config) else none
  | .inclusionList => if .hegota ≤ fork then some preset.MAX_SIGNED_INCLUSION_LIST_SIZE else none
  | _ => none

/-- The bound on the payload length of a topic at a fork, if the fork lists the topic.

It is the largest payload length of the type, held to the size limit of the topic if it has one. -/
def topicPayloadBound (preset : Preset) (config : Config) (fork : Fork) (topic : GossipTopic) :
    Option UInt64 :=
  (topicMessageDesc preset config fork topic).map fun shape =>
    match topic.sizeLimit preset config fork with
    | some limit => min (Networking.ReqResp.payloadBounds config.MAX_PAYLOAD_SIZE shape).2 limit
    | none => (Networking.ReqResp.payloadBounds config.MAX_PAYLOAD_SIZE shape).2

end EthLib.Consensus
