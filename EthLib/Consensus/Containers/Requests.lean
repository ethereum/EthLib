module

public import EthLib.Consensus.Constants
public import EthLib.Consensus.Containers.Builder
public import EthLib.Consensus.Containers.Execution
public import EthLib.Cryptography.Xmss.Types

/-!
# `Consensus.Containers.Requests`

From Electra: the requests that an execution block passes to the beacon chain, and their queues.

[EIP-7685] lets the execution layer pass typed requests to the consensus layer.

[EIP-6110] passes deposits that way, and [EIP-7002] withdrawals and exits.

[EIP-7251] adds consolidations, and queues deposits and partial withdrawals by their balance.

From Gloas the request lists are progressive, as [EIP-7688] specifies.

Each keeps its limit, except the deposit requests, which have none.

Gloas also adds the deposit and exit requests of builders, as [EIP-8282] specifies.

Heze adds the PQ registration requests of validators and builders, for [EIP-8483].

PQ adds the voluntary exit requests of validators, for [EIP-8531].

The beacon chain asks the execution layer to check a payload with a new payload request.

[EIP-7685]: https://eips.ethereum.org/EIPS/eip-7685#consensus-layer
[EIP-6110]: https://eips.ethereum.org/EIPS/eip-6110#consensus-layer
[EIP-7002]: https://eips.ethereum.org/EIPS/eip-7002#consensus-layer
[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[EIP-7688]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7688.md#converted-types
[EIP-8282]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8282.md#consensus-layer-processing
[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#consensus-layer
[EIP-8531]: https://github.com/ethereum/EIPs/blob/caebdb20acad081f068a882f6b834838aa5fe421/EIPS/eip-8531.md#request-types-and-encoding
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss Serialization.Ssz

/-- A deposit that waits in the queue of the state until the churn lets it in. -/
structure PendingDeposit where
  /-- The public key of the validator. -/
  pubkey : BLSPubkey
  /-- The commitment to the key or address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The amount deposited. -/
  amount : Gwei
  /-- The signature of the deposit message, by the key of the validator. -/
  signature : BLSSignature
  /-- The slot at which the deposit entered the queue. -/
  slot : Slot
  deriving DecidableEq, Repr

instance : SszType PendingDeposit :=
  .container ["pubkey", "withdrawal_credentials", "amount", "signature", "slot"]
    (fun d => (d.pubkey, d.withdrawalCredentials, d.amount, d.signature, d.slot))
    (fun (pubkey, withdrawalCredentials, amount, signature, slot) =>
      { pubkey, withdrawalCredentials, amount, signature, slot })

/-- A withdrawal of part of a balance, waiting until it can be paid. -/
structure PendingPartialWithdrawal where
  /-- The validator. -/
  validatorIndex : ValidatorIndex
  /-- The amount to withdraw. -/
  amount : Gwei
  /-- The epoch from which the amount can be withdrawn. -/
  withdrawableEpoch : Epoch
  deriving DecidableEq, Repr

instance : SszType PendingPartialWithdrawal :=
  .container ["validator_index", "amount", "withdrawable_epoch"]
    (fun w => (w.validatorIndex, w.amount, w.withdrawableEpoch))
    (fun (validatorIndex, amount, withdrawableEpoch) =>
      { validatorIndex, amount, withdrawableEpoch })

/-- A consolidation of one validator into another, waiting until the source can be withdrawn. -/
structure PendingConsolidation where
  /-- The validator whose balance moves. -/
  sourceIndex : ValidatorIndex
  /-- The validator that receives the balance. -/
  targetIndex : ValidatorIndex
  deriving DecidableEq, Repr

instance : SszType PendingConsolidation :=
  .container ["source_index", "target_index"] (fun c => (c.sourceIndex, c.targetIndex))
    (fun (sourceIndex, targetIndex) => { sourceIndex, targetIndex })

/-- A deposit as the execution layer reports it from the logs of the deposit contract. -/
structure DepositRequest where
  /-- The public key of the validator. -/
  pubkey : BLSPubkey
  /-- The commitment to the key or address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The amount deposited. -/
  amount : Gwei
  /-- The signature of the deposit message, by the key of the validator. -/
  signature : BLSSignature
  /-- The index of the deposit in the deposit contract. -/
  index : UInt64
  deriving DecidableEq, Repr

instance : SszType DepositRequest :=
  .container ["pubkey", "withdrawal_credentials", "amount", "signature", "index"]
    (fun d => (d.pubkey, d.withdrawalCredentials, d.amount, d.signature, d.index))
    (fun (pubkey, withdrawalCredentials, amount, signature, index) =>
      { pubkey, withdrawalCredentials, amount, signature, index })

/-- A request, sent from the withdrawal address, to withdraw from a validator or to exit it.

An amount of zero asks for a full exit. -/
structure WithdrawalRequest where
  /-- The address that sent the request. -/
  sourceAddress : ExecutionAddress
  /-- The key of the validator. -/
  validatorPubkey : BLSPubkey
  /-- The amount to withdraw. -/
  amount : Gwei
  deriving DecidableEq, Repr

instance : SszType WithdrawalRequest :=
  .container ["source_address", "validator_pubkey", "amount"]
    (fun r => (r.sourceAddress, r.validatorPubkey, r.amount))
    (fun (sourceAddress, validatorPubkey, amount) => { sourceAddress, validatorPubkey, amount })

/-- A request, sent from the withdrawal address of the source, to move its balance to a target. -/
structure ConsolidationRequest where
  /-- The address that sent the request. -/
  sourceAddress : ExecutionAddress
  /-- The key of the validator whose balance moves. -/
  sourcePubkey : BLSPubkey
  /-- The key of the validator that receives the balance. -/
  targetPubkey : BLSPubkey
  deriving DecidableEq, Repr

instance : SszType ConsolidationRequest :=
  .container ["source_address", "source_pubkey", "target_pubkey"]
    (fun r => (r.sourceAddress, r.sourcePubkey, r.targetPubkey))
    (fun (sourceAddress, sourcePubkey, targetPubkey) =>
      { sourceAddress, sourcePubkey, targetPubkey })

/-- From Heze: a request, sent from the withdrawal address, to register PQ data for a validator.

The data has 80 bytes: a 40-byte slot for a leanXMSS key, then 40 bytes that Heze gives no meaning.

If its first 32 bytes are zero, the request is a consolidation instead.

Its last 48 bytes are then the key of the validator to consolidate into. -/
structure ValidatorPQRegistrationRequest where
  /-- The address that sent the request. -/
  sourceAddress : ExecutionAddress
  /-- The key of the validator. -/
  validatorPubkey : BLSPubkey
  /-- The PQ data to register. -/
  pqData : Vector UInt8 80
  /-- The sweep threshold of the validator, that a later fork will interpret. -/
  sweepThreshold : UInt16
  deriving DecidableEq, Repr

instance : SszType ValidatorPQRegistrationRequest :=
  .container ["source_address", "validator_pubkey", "pq_data", "sweep_threshold"]
    (fun r => (r.sourceAddress, r.validatorPubkey, r.pqData, r.sweepThreshold))
    (fun (sourceAddress, validatorPubkey, pqData, sweepThreshold) =>
      ⟨sourceAddress, validatorPubkey, pqData, sweepThreshold⟩)

/-- From Heze: the PQ data that the state holds for a validator.

A registration whose target is another validator is a consolidation into it, with zero data. -/
structure ValidatorPQRegistration where
  /-- The validator. -/
  validatorIndex : ValidatorIndex
  /-- The registered PQ data. -/
  pqData : Vector UInt8 80
  /-- The validator itself, or the target of a consolidation. -/
  targetIndex : ValidatorIndex
  /-- The registered sweep threshold. -/
  sweepThreshold : UInt16
  /-- The slot of the latest write to the registration. -/
  slot : Slot
  deriving DecidableEq, Repr

instance : SszType ValidatorPQRegistration :=
  .container ["validator_index", "pq_data", "target_index", "sweep_threshold", "slot"]
    (fun r => (r.validatorIndex, r.pqData, r.targetIndex, r.sweepThreshold, r.slot))
    (fun (validatorIndex, pqData, targetIndex, sweepThreshold, slot) =>
      ⟨validatorIndex, pqData, targetIndex, sweepThreshold, slot⟩)

/-- From Heze: a request, sent from the address of a builder, to register PQ data for it.

The data has 40 bytes: a slot for a leanXMSS key. -/
structure BuilderPQRegistrationRequest where
  /-- The address that sent the request. -/
  sourceAddress : ExecutionAddress
  /-- The key of the builder. -/
  builderPubkey : BLSPubkey
  /-- The PQ data to register. -/
  pqData : Bytes40
  deriving DecidableEq, Repr

instance : SszType BuilderPQRegistrationRequest :=
  .container ["source_address", "builder_pubkey", "pq_data"]
    (fun r => (r.sourceAddress, r.builderPubkey, r.pqData))
    (fun (sourceAddress, builderPubkey, pqData) => ⟨sourceAddress, builderPubkey, pqData⟩)

/-- From Heze: the PQ data that the state holds for a builder.

It names the builder by its key, since a later builder can take the index of one that left. -/
structure BuilderPQRegistration where
  /-- The key of the builder. -/
  builderPubkey : BLSPubkey
  /-- The registered PQ data. -/
  pqData : Bytes40
  /-- The slot of the latest write to the registration. -/
  slot : Slot
  deriving DecidableEq, Repr

instance : SszType BuilderPQRegistration :=
  .container ["builder_pubkey", "pq_data", "slot"] (fun r => (r.builderPubkey, r.pqData, r.slot))
    (fun (builderPubkey, pqData, slot) => ⟨builderPubkey, pqData, slot⟩)

/-- From Heze: the validator PQ registration requests of one execution payload, with a limit. -/
abbrev ValidatorPQRegistrationRequests (preset : Preset) :=
  LimitedProgressiveList ValidatorPQRegistrationRequest
    preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat

/-- From Heze: the PQ data of validators, at most one entry for each, with no limit. -/
abbrev ValidatorPQRegistrations := ProgressiveList ValidatorPQRegistration

/-- From Heze: the builder PQ registration requests of one execution payload, with a limit. -/
abbrev BuilderPQRegistrationRequests (preset : Preset) :=
  LimitedProgressiveList BuilderPQRegistrationRequest
    preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat

/-- From Heze: the PQ data of builders, at most one entry for each, with no limit. -/
abbrev BuilderPQRegistrations := ProgressiveList BuilderPQRegistration

/-- From PQ: the request of the execution layer that a validator exit.

The system contract checks the signature of the exit by the key, so the request carries none.

[EIP-8531] adds the request.

[Its contract][entry point] takes only a signature at one of the reserved leaves.

[EIP-8531]: https://github.com/ethereum/EIPs/blob/caebdb20acad081f068a882f6b834838aa5fe421/EIPS/eip-8531.md#request-types-and-encoding
[entry point]: https://github.com/ethereum/EIPs/blob/caebdb20acad081f068a882f6b834838aa5fe421/EIPS/eip-8531.md#entry-point -/
structure VoluntaryExitRequest where
  /-- The leanXMSS key of the validator. -/
  pubkey : XMSSPubkey
  deriving DecidableEq, Repr

instance : SszType VoluntaryExitRequest :=
  .container ["pubkey"] (fun r => r.pubkey) (fun pubkey => ⟨pubkey⟩)

/-- From PQ: the voluntary exit requests of one execution payload, with a limit. -/
abbrev VoluntaryExitRequests (preset : Preset) :=
  LimitedProgressiveList VoluntaryExitRequest preset.MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD.toNat

/-- The deposit requests of one execution block.

From Gloas their count has no limit in its type. -/
abbrev DepositRequests (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork DepositRequest preset.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat none

/-- The withdrawal requests of one execution block. -/
abbrev WithdrawalRequests (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork WithdrawalRequest preset.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat
    (some preset.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat)

/-- The consolidation requests of one execution block. -/
abbrev ConsolidationRequests (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork ConsolidationRequest
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat
    (some preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat)

/-- The requests of one execution block, one list for each type. -/
structure ExecutionRequests (preset : Preset) (fork : Fork) where
  /-- The deposit requests. -/
  deposits : DepositRequests preset fork
  /-- The withdrawal requests. -/
  withdrawals : WithdrawalRequests preset fork
  /-- The consolidation requests. -/
  consolidations : ConsolidationRequests preset fork
  /-- From Gloas: the deposit requests of builders. -/
  builderDeposits : Since .glamsterdam fork (BuilderDepositRequests preset)
  /-- From Gloas: the exit requests of builders. -/
  builderExits : Since .glamsterdam fork (BuilderExitRequests preset)
  /-- From Heze: the PQ registration requests of validators. -/
  validatorPqRegistrations : Since .hegota fork (ValidatorPQRegistrationRequests preset)
  /-- From Heze: the PQ registration requests of builders. -/
  builderPqRegistrations : Since .hegota fork (BuilderPQRegistrationRequests preset)
  /-- From PQ: the voluntary exit requests of validators. -/
  voluntaryExits : Since .pq fork (VoluntaryExitRequests preset)

namespace ExecutionRequests

/-- The requests with every list empty. -/
def empty (preset : Preset) (fork : Fork) : ExecutionRequests preset fork where
  deposits := ⟨#[], withinBound_zero _⟩
  withdrawals := ⟨#[], withinBound_zero _⟩
  consolidations := ⟨#[], withinBound_zero _⟩
  builderDeposits := fun _ => ⟨#[], Nat.zero_le _⟩
  builderExits := fun _ => ⟨#[], Nat.zero_le _⟩
  validatorPqRegistrations := fun _ => ⟨#[], Nat.zero_le _⟩
  builderPqRegistrations := fun _ => ⟨#[], Nat.zero_le _⟩
  voluntaryExits := fun _ => ⟨#[], Nat.zero_le _⟩

/-- From Gloas: the requests of any fork in the form of a fork from Gloas on.

A list that the target fork lacks is dropped, and a list that the requests lack is empty. -/
def toFork {preset : Preset} {fork : Fork} (requests : ExecutionRequests preset fork)
    (target : Fork) (gloas : .glamsterdam ≤ target) : ExecutionRequests preset target where
  -- The lists of every fork keep their requests.
  --
  -- From Gloas the deposits have no limit, and the other two lists keep the limits of every fork.
  deposits := ⟨requests.deposits.data,
    withinBound_forkLimit_none fun before => absurd gloas (Nat.not_le_of_lt before)⟩
  withdrawals :=
    ⟨requests.withdrawals.data, withinBound_forkLimit_same requests.withdrawals.size_le_limit⟩
  consolidations := ⟨requests.consolidations.data,
    withinBound_forkLimit_same requests.consolidations.size_le_limit⟩
  -- Each list from a later fork keeps its requests where the requests have it, else it is empty.
  builderDeposits := fun _ =>
    if since : .glamsterdam ≤ fork then requests.builderDeposits since else ⟨#[], Nat.zero_le _⟩
  builderExits := fun _ =>
    if since : .glamsterdam ≤ fork then requests.builderExits since else ⟨#[], Nat.zero_le _⟩
  validatorPqRegistrations := fun _ =>
    if since : .hegota ≤ fork then requests.validatorPqRegistrations since else ⟨#[], Nat.zero_le _⟩
  builderPqRegistrations := fun _ =>
    if since : .hegota ≤ fork then requests.builderPqRegistrations since else ⟨#[], Nat.zero_le _⟩
  voluntaryExits := fun _ =>
    if since : .pq ≤ fork then requests.voluntaryExits since else ⟨#[], Nat.zero_le _⟩

/-- The names of the fields of the requests at a fork, in their order. -/
def names (fork : Fork) : List String :=
  ["deposits", "withdrawals", "consolidations"] ++
  sinceNames .glamsterdam fork ["builder_deposits", "builder_exits"] ++
  sinceNames .hegota fork ["validator_pq_registrations", "builder_pq_registrations"] ++
  sinceNames .pq fork ["voluntary_exits"]

/-- From Gloas: the layout of the requests, their five fields in their order.

From Heze the two lists of PQ registrations follow them.

From PQ the list of voluntary exits follows those. -/
def activeFields (fork : Fork) : List Bool :=
  if .pq ≤ fork then List.replicate 8 true
  else if .hegota ≤ fork then List.replicate 7 true else List.replicate 5 true

instance {preset : Preset} {fork : Fork} : SszType (ExecutionRequests preset fork) :=
  .forkContainer .glamsterdam fork (activeFields fork) (names fork)
    (fun r => (r.deposits, r.withdrawals, r.consolidations, r.builderDeposits, r.builderExits,
      r.validatorPqRegistrations, r.builderPqRegistrations, r.voluntaryExits))
    (fun (deposits, withdrawals, consolidations, builderDeposits, builderExits,
        validatorPqRegistrations, builderPqRegistrations, voluntaryExits) =>
      { deposits, withdrawals, consolidations, builderDeposits, builderExits,
        validatorPqRegistrations, builderPqRegistrations, voluntaryExits })

/-- One list of requests: its type, the number of its requests, and its SSZ bytes. -/
structure TypedList where
  /-- The type of the requests. -/
  type : Vector UInt8 1
  /-- The number of requests. -/
  count : Nat
  /-- The SSZ bytes of the list. -/
  bytes : Except Err ByteArray

/-- Each list of the requests with its type, in the order of the types. -/
def typedLists {preset : Preset} {fork : Fork} (requests : ExecutionRequests preset fork) :
    List TypedList :=
  [{ type := DEPOSIT_REQUEST_TYPE
     count := requests.deposits.data.size
     bytes := SszType.serialize requests.deposits },
    { type := WITHDRAWAL_REQUEST_TYPE
      count := requests.withdrawals.data.size
      bytes := SszType.serialize requests.withdrawals },
    { type := CONSOLIDATION_REQUEST_TYPE
      count := requests.consolidations.data.size
      bytes := SszType.serialize requests.consolidations }] ++
  (if gloas : .glamsterdam ≤ fork then
    [{ type := BUILDER_DEPOSIT_REQUEST_TYPE
       count := (requests.builderDeposits gloas).data.size
       bytes := SszType.serialize (requests.builderDeposits gloas) },
      { type := BUILDER_EXIT_REQUEST_TYPE
        count := (requests.builderExits gloas).data.size
        bytes := SszType.serialize (requests.builderExits gloas) }]
  else []) ++
  (if heze : .hegota ≤ fork then
    [{ type := VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE
       count := (requests.validatorPqRegistrations heze).data.size
       bytes := SszType.serialize (requests.validatorPqRegistrations heze) },
      { type := BUILDER_PQ_REGISTRATION_REQUEST_TYPE
        count := (requests.builderPqRegistrations heze).data.size
        bytes := SszType.serialize (requests.builderPqRegistrations heze) }]
  else []) ++
  if pq : .pq ≤ fork then
    [{ type := VOLUNTARY_EXIT_REQUEST_TYPE
       count := (requests.voluntaryExits pq).data.size
       bytes := SszType.serialize (requests.voluntaryExits pq) }]
  else []

end ExecutionRequests

/-- From Electra: the requests as the execution layer receives them, by [EIP-7685].

Each nonempty list gives its type byte followed by its SSZ bytes, in the order of the types.

An empty list gives nothing.

[EIP-7685]: https://eips.ethereum.org/EIPS/eip-7685#execution-layer -/
def getExecutionRequestsList {preset : Preset} {fork : Fork}
    (requests : ExecutionRequests preset fork) : Except Err (List ByteArray) :=
  (requests.typedLists.filter (·.count != 0)).mapM fun list => do
    return ⟨list.type.toArray⟩ ++ (← list.bytes)

/-- From Deneb: the versioned hashes of the blobs of an execution payload. -/
abbrev VersionedHashes (preset : Preset) :=
  SszList VersionedHash preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat

/-- From Bellatrix: what the beacon chain gives the execution layer to check a payload.

Deneb adds the versioned hashes of the blobs and the root of the parent beacon block.

Electra adds the requests of the payload. -/
structure NewPayloadRequest (preset : Preset) (fork : Fork) where
  /-- The payload. -/
  executionPayload : ExecutionPayload preset fork
  /-- From Deneb: the versioned hashes of the blobs that the payload commits to. -/
  versionedHashes : Since .dencun fork (VersionedHashes preset)
  /-- From Deneb: the root of the parent beacon block. -/
  parentBeaconBlockRoot : Since .dencun fork Root
  /-- From Electra: the requests of the payload. -/
  executionRequests : Since .pectra fork (ExecutionRequests preset fork)

namespace NewPayloadRequest

/-- The names of the fields of a new payload request at a fork, in their order. -/
def names (fork : Fork) : List String :=
  ["execution_payload"] ++
  sinceNames .dencun fork ["versioned_hashes", "parent_beacon_block_root"] ++
  sinceNames .pectra fork ["execution_requests"]

/-- From Gloas: the layout of a new payload request, its four fields in their order. -/
def activeFields : List Bool := [true, true, true, true]

instance {preset : Preset} {fork : Fork} : SszType (NewPayloadRequest preset fork) :=
  .forkContainer .glamsterdam fork activeFields (names fork)
    (fun r => (r.executionPayload, r.versionedHashes, r.parentBeaconBlockRoot,
      r.executionRequests))
    (fun (executionPayload, versionedHashes, parentBeaconBlockRoot, executionRequests) =>
      { executionPayload, versionedHashes, parentBeaconBlockRoot, executionRequests })

end NewPayloadRequest

end EthLib.Consensus
