module

public import EthLib.Consensus.Containers.Attestation
public import EthLib.Consensus.Containers.Bid
public import EthLib.Consensus.Containers.Execution
public import EthLib.Consensus.Containers.Operations
public import EthLib.Consensus.Containers.PayloadAttestation
public import EthLib.Consensus.Containers.Requests
public import EthLib.Consensus.Containers.SyncCommittee
public import EthLib.Cryptography.Kzg.Core
public import EthLib.Cryptography.Vrf
public import EthLib.Serialization.Ssz.Type.Default

/-!
# `Consensus.Containers.Block`

The beacon block, its body and its signed form, at every fork.

The body is one type for every fork, and each fork adds its fields after those of the forks before.

A field that a later fork adds holds nothing at the forks before it, and its codec skips it.

So does a field that a later fork removes, from that fork on.

From Gloas the body is a progressive container, and its lists are progressive with their limits.

The deposits then have the limit 0.

[EIP-7688] makes that change.

A progressive container keeps a gap where a later fork removes a field.

So the fields that remain keep their places in the tree, and their proofs stay valid.

[EIP-7688]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7688.md#converted-types
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Kzg Serialization.Ssz Cryptography.Xmss Cryptography.Vrf

/-- The proposer slashings of a block. -/
abbrev ProposerSlashings (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork (ProposerSlashing fork) preset.MAX_PROPOSER_SLASHINGS.toNat
    (some preset.MAX_PROPOSER_SLASHINGS.toNat)

/-- The attester slashings of a block. -/
abbrev AttesterSlashings (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork (AttesterSlashing preset fork)
    (parameters preset fork).MAX_ATTESTER_SLASHINGS.toNat
    (some (parameters preset fork).MAX_ATTESTER_SLASHINGS.toNat)

/-- The attestations of a block. -/
abbrev Attestations (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork (Attestation preset fork)
    (parameters preset fork).MAX_ATTESTATIONS.toNat
    (some (parameters preset fork).MAX_ATTESTATIONS.toNat)

/-- The deposits of a block.

From Gloas a block holds none, since deposits come as requests of the execution layer. -/
abbrev Deposits (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork Deposit preset.MAX_DEPOSITS.toNat (some 0)

/-- The voluntary exits of a block. -/
abbrev VoluntaryExits (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork SignedVoluntaryExit preset.MAX_VOLUNTARY_EXITS.toNat
    (some preset.MAX_VOLUNTARY_EXITS.toNat)

/-- From Capella: the changes of withdrawal credentials of a block. -/
abbrev BLSToExecutionChanges (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork SignedBLSToExecutionChange
    preset.MAX_BLS_TO_EXECUTION_CHANGES.toNat (some preset.MAX_BLS_TO_EXECUTION_CHANGES.toNat)

/-- The body of a beacon block: the operations and data that the proposer includes.

Altair adds the sync aggregate, and Bellatrix the execution payload.

Capella adds the changes of withdrawal credentials.

Deneb adds the commitments to the blobs of [EIP-4844], and Electra the requests of [EIP-7685].

Gloas moves the payload and the requests to the envelope of the builder.

It moves the commitments to the bid of the builder.

In their place it adds the bid of the builder, the payload votes and the parent's requests.

[EIP-7732] specifies these changes.

Heze removes the vote on the deposit contract and the deposits, as [EIP-8015] asks.

On 2026-11-03 EIP-8015 was a Draft that EIP-8081 only considers for Hegotá.

PQ removes the sync aggregate, the changes of credentials and the payload votes, as [EIP-8530] asks.

It also removes the voluntary exits, which become requests of the execution layer.

It adds one STARK proof of the signatures of all the attestations of the block, which carry none.

Its RANDAO reveal becomes a VRF reveal of the slot, not a BLS signature, as [EIP-8530][vrf] asks.

[EIP-4844]: https://eips.ethereum.org/EIPS/eip-4844#consensus-layer-validation
[EIP-7685]: https://eips.ethereum.org/EIPS/eip-7685#consensus-layer
[EIP-7732]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7732.md#modified-containers
[EIP-8015]: https://github.com/ethereum/EIPs/blob/0ebff04bf89b696d51ebf2ff9d029940ef3ed693/EIPS/eip-8015.md#beaconblockbody-modifications
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#removed-features
[vrf]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#randao-reveals
-/
structure BeaconBlockBody (preset : Preset) (fork : Fork) where
  /-- Before PQ: the proposer's signature of the epoch, which feeds the RANDAO mix. -/
  randaoReveal : Until .pq fork BLSSignature
  /-- From PQ: the proposer's VRF reveal of the slot, which feeds the RANDAO mix. -/
  vrfReveal : Since .pq fork VRFProof
  /-- Before Heze: the proposer's vote on the deposit contract of the execution layer. -/
  eth1Data : Until .hegota fork Eth1Data
  /-- Free bytes that the proposer chooses. -/
  graffiti : Bytes32
  /-- The proposer slashings. -/
  proposerSlashings : ProposerSlashings preset fork
  /-- The attester slashings. -/
  attesterSlashings : AttesterSlashings preset fork
  /-- The attestations. -/
  attestations : Attestations preset fork
  /-- Before Heze: the deposits. -/
  deposits : Until .hegota fork (Deposits preset fork)
  /-- Before PQ: the voluntary exits. -/
  voluntaryExits : Until .pq fork (VoluntaryExits preset fork)
  /-- From Altair to Heze: the signature of the sync committee on the parent block. -/
  syncAggregate : During .altair .pq fork (SyncAggregate preset)
  /-- From Bellatrix to Fulu: the execution payload. -/
  executionPayload : During .bellatrix .glamsterdam fork (ExecutionPayload preset fork)
  /-- From Capella to Heze: the changes of withdrawal credentials. -/
  blsToExecutionChanges : During .shapella .pq fork (BLSToExecutionChanges preset fork)
  /-- From Deneb to Fulu: the commitments to the blobs of the block. -/
  blobKzgCommitments : During .dencun .glamsterdam fork (BlobKZGCommitments preset fork)
  /-- From Electra to Fulu: the requests of the execution payload. -/
  executionRequests : During .pectra .glamsterdam fork (ExecutionRequests preset fork)
  /-- From Gloas: the bid of the builder whose payload the block takes. -/
  signedExecutionPayloadBid : Since .glamsterdam fork (SignedExecutionPayloadBid preset fork)
  /-- From Gloas to Heze: the payload votes on the parent block. -/
  payloadAttestations : During .glamsterdam .pq fork (PayloadAttestations preset)
  /-- From Gloas: the requests of the payload of the parent block. -/
  parentExecutionRequests : Since .glamsterdam fork (ExecutionRequests preset fork)
  /-- From PQ: the STARK proof of the signatures of the attestations of the block. -/
  proof : Since .pq fork (AttestationProof preset)

namespace BeaconBlockBody

/-- The names of the fields of a body at a fork, in their order. -/
def names (fork : Fork) : List String :=
  ["randao_reveal"] ++ untilNames .hegota fork ["eth1_data"] ++
  ["graffiti", "proposer_slashings", "attester_slashings", "attestations"] ++
  untilNames .hegota fork ["deposits"] ++ untilNames .pq fork ["voluntary_exits"] ++
  duringNames .altair .pq fork ["sync_aggregate"] ++
  duringNames .bellatrix .glamsterdam fork ["execution_payload"] ++
  duringNames .shapella .pq fork ["bls_to_execution_changes"] ++
  duringNames .dencun .glamsterdam fork ["blob_kzg_commitments"] ++
  duringNames .pectra .glamsterdam fork ["execution_requests"] ++
  sinceNames .glamsterdam fork ["signed_execution_payload_bid"] ++
  duringNames .glamsterdam .pq fork ["payload_attestations"] ++
  sinceNames .glamsterdam fork ["parent_execution_requests"] ++ sinceNames .pq fork ["proof"]

/-- From Gloas: the layout of a body, thirteen places in their order, and fourteen from PQ.

From Heze the places of the vote on the deposit contract and of the deposits stay empty.

From PQ so do four more places.

They are those of the voluntary exits, the sync aggregate, the changes of credentials and the votes.

The proof of PQ takes place 13.

The Gloas beacon chain specification gives the layout before Heze, §BeaconBlockBody. -/
def activeFields (fork : Fork) : List Bool :=
  if .pq ≤ fork then
    [true, false, true, true, true, true, false, false, false, false, true, false, true, true]
  else if .hegota ≤ fork then
    [true, false, true, true, true, true, false, true, true, true, true, true, true]
  else List.replicate 13 true

instance {preset : Preset} {fork : Fork} : SszType (BeaconBlockBody preset fork) :=
  .forkContainer .glamsterdam fork (activeFields fork) (names fork)
    (fun b => (b.randaoReveal, b.vrfReveal, b.eth1Data, b.graffiti, b.proposerSlashings,
      b.attesterSlashings, b.attestations, b.deposits, b.voluntaryExits, b.syncAggregate,
      b.executionPayload, b.blsToExecutionChanges, b.blobKzgCommitments, b.executionRequests,
      b.signedExecutionPayloadBid, b.payloadAttestations, b.parentExecutionRequests, b.proof))
    (fun (randaoReveal, vrfReveal, eth1Data, graffiti, proposerSlashings, attesterSlashings,
        attestations, deposits, voluntaryExits, syncAggregate, executionPayload,
        blsToExecutionChanges, blobKzgCommitments, executionRequests, signedExecutionPayloadBid,
        payloadAttestations, parentExecutionRequests, proof) =>
      { randaoReveal, vrfReveal
        eth1Data
        graffiti
        proposerSlashings
        attesterSlashings
        attestations
        deposits
        voluntaryExits
        syncAggregate
        executionPayload
        blsToExecutionChanges
        blobKzgCommitments
        executionRequests
        signedExecutionPayloadBid
        payloadAttestations
        parentExecutionRequests, proof })

/-- The voluntary exits of a body, and none at a fork without them. -/
def exits (body : BeaconBlockBody preset fork) : Array SignedVoluntaryExit :=
  -- Before PQ the body holds them.
  if before : fork < .pq then (body.voluntaryExits before).data else #[]

/-- The changes of withdrawal credentials of a body, and none at a fork without them. -/
def credentialChanges (body : BeaconBlockBody preset fork) : Array SignedBLSToExecutionChange :=
  -- From Capella to Heze the body holds them.
  if during : .shapella ≤ fork ∧ fork < .pq then (body.blsToExecutionChanges during).data
  else #[]

/-- The payload votes of a body, and none at a fork without them. -/
def payloadVotes (body : BeaconBlockBody preset fork) : Array (PayloadAttestation preset) :=
  -- From Gloas to Heze the body holds them.
  if during : .glamsterdam ≤ fork ∧ fork < .pq then (body.payloadAttestations during).data
  else #[]

end BeaconBlockBody

/-- A beacon block: its slot, its proposer, the roots it links to, and its body. -/
structure BeaconBlock (preset : Preset) (fork : Fork) where
  /-- The slot of the block. -/
  slot : Slot
  /-- The validator that proposed the block. -/
  proposerIndex : ValidatorIndex
  /-- The root of the parent block. -/
  parentRoot : Root
  /-- The root of the state after the block. -/
  stateRoot : Root
  /-- The body of the block. -/
  body : BeaconBlockBody preset fork

instance {preset : Preset} {fork : Fork} : SszType (BeaconBlock preset fork) :=
  .container ["slot", "proposer_index", "parent_root", "state_root", "body"]
    (fun b => (b.slot, b.proposerIndex, b.parentRoot, b.stateRoot, b.body))
    (fun (slot, proposerIndex, parentRoot, stateRoot, body) =>
      { slot, proposerIndex, parentRoot, stateRoot, body })

/-- The genesis block: the root of the genesis state, and every other field at its default.

The default of each field is its SSZ default: zero, or an empty list.

A body with no default is an error. -/
def BeaconBlock.genesis (preset : Preset) (fork : Fork) (stateRoot : Root) :
    Except Err (BeaconBlock preset fork) := do
  let body ← SszType.ofValue (← (SszType.desc (BeaconBlockBody preset fork)).default)
  return { slot := 0, proposerIndex := 0, parentRoot := Vector.replicate 32 0, stateRoot, body }

/-- A beacon block with the signature of its proposer.

The signature is BLS before PQ, and leanXMSS from PQ, as [EIP-8530][eip-8530] specifies.

EthLib follows the consensus specification, whose check accepts a signature at any leaf.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/
structure SignedBeaconBlock (preset : Preset) (fork : Fork) where
  /-- The block. -/
  message : BeaconBlock preset fork
  /-- Before PQ: the BLS signature of the block by its proposer. -/
  signature : Until .pq fork BLSSignature
  /-- From PQ: the leanXMSS signature of the block by its proposer. -/
  xmssSignature : Since .pq fork XMSSSignature

instance {preset : Preset} {fork : Fork} : SszType (SignedBeaconBlock preset fork) :=
  .container ["message", "signature"] (fun s => (s.message, s.signature, s.xmssSignature))
    (fun (message, signature, xmssSignature) => { message, signature, xmssSignature })

end EthLib.Consensus
