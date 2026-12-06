module

public import EthLib.Consensus.Exports.HonestProposer
public import EthLib.Consensus.Exports.HonestValidator
public import EthLib.Consensus.HonestAggregation

/-!
# `Exports.HonestAggregation`

C-ABI exports of the vote of an honest attester and of the aggregates of votes.

A state, attestation data, a vote and a sync committee come as SSZ bytes, at a fork up to Heze.

One export builds the attestation data of an attester, from the head block and its state.

Two exports build the vote of a validator.

It is an attestation before Electra, and a single attestation from Electra.

One export aggregates the signatures of attestations, with none at the point at infinity.

Two exports build an aggregate, of attestations before Electra and of single attestations from it.

One export builds the contribution of a sync subcommittee, from Altair.

A secret key is 32 big-endian bytes, and the configuration of a name holds, with its replacements.

An input that does not decode, an unknown name or a fork without the rule has code 0.
-/

public section

namespace EthLib.Consensus.Exports

open Lean Base Serialization.Ssz Cryptography.Bls
open EthLib.Exports (Result PyValue UnreadArgument pyExport rejectArgument toResult)

/-- A secret key from its bytes, or code 0. -/
def secretKeyOf (bytes : ByteArray) : Result Signatures.SecretKey :=
  toResult none ((Signatures.SecretKey.fromBytes bytes).mapError fun _ =>
    UnreadArgument.mk "the secret key is not a nonzero scalar below the group order")

/-- A status of a payload in the fork choice, from its code, or code 0.

Code 0 is empty, 1 is full and 2 is pending. -/
def payloadStatusOf (code : UInt64) : Result PayloadStatus :=
  match code with
  | 0 => return .empty
  | 1 => return .full
  | 2 => return .pending
  | _ => rejectArgument none s!"unknown payload status {code}"

/-- The attestation data of an attester, from the head block and the state at its slot, as SSZ.

The preset and the fork are named in UTF-8, and the root of the head block comes as 32 bytes.

The slot of the head block and the status of its payload change the data only from Gloas.

The code of the status is 0 for empty, 1 for full and 2 for pending.

Any other code has code 0, at every fork. -/
@[export eth_consensus_get_attestation_data]
def getAttestationDataExport (name fork state headRoot : ByteArray)
    (headSlot committeeIndex payloadStatus : UInt64) : Result ByteArray := do
  let (preset, fork) ← transitionPresetAndFork name fork
  let state ← decodeInput (BeaconState preset fork) state
  let headRoot ← decodeInput Root headRoot
  let payloadStatus ← payloadStatusOf payloadStatus
  let data ← toResult none (getAttestationData state headRoot headSlot committeeIndex payloadStatus)
  toResult none ((SszType.serialize data).mapError fun e =>
    UnreadArgument.mk s!"attestation data rejected: {reprStr e}")

/-- The aggregate of the signatures of attestations, as 96 bytes, or none at infinity. -/
def getAggregateSignatureOf (args : String × String × List ByteArray) :
    Result (Option ByteArray) := do
  let (name, fork, attestations) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let ⟨before⟩ ← holds (fork < .pq) s!"no aggregate signature at {fork.name}"
  let attestations ← attestations.mapM (decodeInput (Attestation preset fork))
  let signature ←
    toResult none ((getAggregateSignature before attestations).mapError ValidatorDutyError.bls)
  return signature.map packBytes

/-- The aggregate of the signatures of attestations, as 96 bytes, or none at infinity.

The preset and the fork are named by `str`, and each attestation comes as SSZ bytes. -/
@[export eth_consensus_get_aggregate_signature]
def getAggregateSignatureExport (args : PyValue) : Result PyValue :=
  pyExport getAggregateSignatureOf args

/-- Before Electra: the attestation of a validator on attestation data, as SSZ bytes. -/
def constructAttestationOf
    (args : String × String × ByteArray × Option PyValue × ByteArray × UInt64 × ByteArray) :
    Result ByteArray := do
  let (name, fork, state, replacements, data, validatorIndex, secretKey) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let config ← configWithValue name replacements
  let ⟨before⟩ ← holds (fork < .pectra) s!"no attestation of one validator at {fork.name}"
  let state ← decodeInput (BeaconState preset fork) state
  let data ← decodeInput AttestationData data
  let attestation ← toResult none
    (constructAttestation config state before data validatorIndex (← secretKeyOf secretKey))
  toResult none ((SszType.serialize attestation).mapError fun e =>
    UnreadArgument.mk s!"attestation rejected: {reprStr e}")

/-- Before Electra: the attestation of a validator on attestation data, as SSZ bytes.

The preset, the configuration and the fork are named by `str`. -/
@[export eth_consensus_construct_attestation]
def constructAttestationExport (args : PyValue) : Result PyValue :=
  pyExport constructAttestationOf args

/-- From Electra: the single attestation of a validator in a committee, as SSZ bytes. -/
def constructSingleAttestationOf
    (args : String × String × ByteArray × Option PyValue × ByteArray × UInt64 × UInt64 ×
      ByteArray) :
    Result ByteArray := do
  let (name, fork, state, replacements, data, committeeIndex, validatorIndex, secretKey) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let config ← configWithValue name replacements
  let ⟨_⟩ ← holds (.pectra ≤ fork) s!"no single attestation at {fork.name}"
  let ⟨before⟩ ← holds (fork < .pq) s!"no BLS single attestation at {fork.name}"
  let state ← decodeInput (BeaconState preset fork) state
  let data ← decodeInput AttestationData data
  let key ← secretKeyOf secretKey
  let single ← toResult none (constructSingleAttestation config state .zero data committeeIndex
    validatorIndex (fun _ => key) fun pq => absurd before (Nat.not_lt_of_le pq))
  toResult none ((SszType.serialize single).mapError fun e =>
    UnreadArgument.mk s!"attestation rejected: {reprStr e}")

/-- From Electra: the single attestation of a validator in a committee, as SSZ bytes.

The preset, the configuration and the fork are named by `str`. -/
@[export eth_consensus_construct_single_attestation]
def constructSingleAttestationExport (args : PyValue) : Result PyValue :=
  pyExport constructSingleAttestationOf args

/-- Before Electra: the aggregate of the attestations that vote for attestation data, as SSZ bytes.

The preset and the fork are named in UTF-8, and each attestation comes as SSZ bytes. -/
@[export eth_consensus_construct_aggregate]
def constructAggregateExport (name fork state data : ByteArray) (attestations : Array ByteArray) :
    Result ByteArray := do
  let (preset, fork) ← transitionPresetAndFork name fork
  let ⟨before⟩ ← holds (fork < .pectra) s!"no aggregate of attestations at {fork.name}"
  let state ← decodeInput (BeaconState preset fork) state
  let data ← decodeInput AttestationData data
  let attestations ← attestations.toList.mapM (decodeInput (Attestation preset fork))
  let aggregate ← toResult none (constructAggregate (← configOf (← nameOf name)) state before data
    attestations)
  toResult none ((SszType.serialize aggregate).mapError fun e =>
    UnreadArgument.mk s!"aggregate rejected: {reprStr e}")

/-- From Electra: the aggregate of the single attestations of a committee, as SSZ bytes.

The preset and the fork are named in UTF-8, and each single attestation comes as SSZ bytes. -/
@[export eth_consensus_construct_aggregate_of_single_attestations]
def constructAggregateOfSingleAttestationsExport (name fork state data : ByteArray)
    (committeeIndex : UInt64) (singles : Array ByteArray) : Result ByteArray := do
  let (preset, fork) ← transitionPresetAndFork name fork
  let ⟨_⟩ ← holds (.pectra ≤ fork) s!"no aggregate of single attestations at {fork.name}"
  let state ← decodeInput (BeaconState preset fork) state
  let data ← decodeInput AttestationData data
  let singles ← singles.toList.mapM (decodeInput (SingleAttestation fork))
  let aggregate ← toResult none
    (constructAggregateOfSingleAttestations (← configOf (← nameOf name)) state data committeeIndex
      singles)
  toResult none ((SszType.serialize aggregate).mapError fun e =>
    UnreadArgument.mk s!"aggregate rejected: {reprStr e}")

/-- From Altair: the contribution of a subcommittee from sync committee messages, as SSZ bytes.

The preset and the fork are named in UTF-8.

The sync committee, the block root and each message come as SSZ bytes. -/
@[export eth_consensus_construct_sync_committee_contribution]
def constructSyncCommitteeContributionExport (name fork state committee blockRoot : ByteArray)
    (subcommitteeIndex : UInt64) (messages : Array ByteArray) : Result ByteArray := do
  let (preset, fork) ← transitionPresetAndFork name fork
  let ⟨_⟩ ← altairOf fork
  let state ← decodeInput (BeaconState preset fork) state
  let committee ← decodeInput (SyncCommittee preset) committee
  let blockRoot ← decodeInput Root blockRoot
  let messages ← messages.toList.mapM (decodeInput SyncCommitteeMessage)
  let contribution ← toResult none (constructSyncCommitteeContribution state committee blockRoot
    subcommitteeIndex messages)
  toResult none ((SszType.serialize contribution).mapError fun e =>
    UnreadArgument.mk s!"contribution rejected: {reprStr e}")

end EthLib.Consensus.Exports
