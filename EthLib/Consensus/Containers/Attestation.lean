module

public import EthLib.Base.Fork
public import EthLib.Consensus.Containers.Misc
public import EthLib.Serialization.Ssz.Typed.ForkKind
public import EthLib.Serialization.Ssz.Typed.Since

/-!
# `Consensus.Containers.Attestation`

Attestations, their indexed form, attester slashings and aggregates, at every fork.

Before Electra an attestation covers one committee.

From Electra one attestation covers several committees of a slot, as [EIP-7549] specifies.

Its bits then run over all those committees, and a bit vector says which committees take part.

From Gloas the bits and the indices are progressive lists, and they keep their limit.

An attestation and its indexed form are then progressive containers, as [EIP-7688] specifies.

The other containers here only hold those two, so their own kind does not change.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
[EIP-7688]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7688.md#converted-types
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

/-- A STARK proof of the leanXMSS signatures of attestations, as its bytes. -/
abbrev AttestationProof (preset : Preset) := SszList UInt8 preset.MAX_STARK_PROOF_SIZE.toNat

/-- The most committees in one slot at a fork, which is the number of committee bits.

From PQ it is the number of that fork. -/
def maxCommitteesPerSlot (preset : Preset) (fork : Fork) : UInt64 :=
  if .pq ≤ fork then preset.MAX_COMMITTEES_PER_SLOT_PQ else preset.MAX_COMMITTEES_PER_SLOT

/-- The largest number of validators that one attestation covers at a fork.

Before Electra it is the largest size of a committee.

From Electra it is that size times the most committees in a slot. -/
def maxAttesters (preset : Preset) (fork : Fork) : Nat :=
  if .pectra ≤ fork then
    preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * (maxCommitteesPerSlot preset fork).toNat
  else preset.MAX_VALIDATORS_PER_COMMITTEE.toNat

/-- An aggregate vote of validators, with one bit for each validator that signed.

From PQ it carries no signature: a STARK proof elsewhere shows the signatures of its validators.

[EIP-8530][eip-8530] specifies the change.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
structure Attestation (preset : Preset) (fork : Fork) where
  /-- One bit for each member of the committees, in committee order, set when it signed. -/
  aggregationBits :
    ForkBitlist .glamsterdam fork (maxAttesters preset fork) (some (maxAttesters preset fork))
  /-- What the validators vote for. -/
  data : AttestationData
  /-- Before PQ: the aggregate signature of the validators whose bit is set. -/
  signature : Until .pq fork BLSSignature
  /-- From Electra: one bit for each committee of the slot, set when it takes part. -/
  committeeBits : Since .pectra fork (Bitvector (maxCommitteesPerSlot preset fork).toNat)

namespace Attestation

/-- The names of the fields of an attestation at a fork, in their order. -/
def names (fork : Fork) : List String :=
  ["aggregation_bits", "data"] ++ untilNames .pq fork ["signature"] ++
    sinceNames .pectra fork ["committee_bits"]

/-- From Gloas: the layout of an attestation, four places in their order.

From PQ the place of the signature stays empty.

The Gloas beacon chain specification gives the layout before PQ, §Attestation. -/
def activeFields (fork : Fork) : List Bool :=
  if .pq ≤ fork then [true, true, false, true] else [true, true, true, true]

instance {preset : Preset} {fork : Fork} : SszType (Attestation preset fork) :=
  .forkContainer .glamsterdam fork (activeFields fork) (names fork)
    (fun a => (a.aggregationBits, a.data, a.signature, a.committeeBits))
    (fun (aggregationBits, data, signature, committeeBits) =>
      { aggregationBits, data, signature, committeeBits })

end Attestation

/-- An attestation with the indices of the validators that signed, in place of their bits.

Before PQ it carries their aggregate signature.

From PQ it carries a STARK proof of their signatures, as [EIP-8530][eip-8530] specifies.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
structure IndexedAttestation (preset : Preset) (fork : Fork) where
  /-- The indices of the validators that signed. -/
  attestingIndices :
    ForkList .glamsterdam fork ValidatorIndex (maxAttesters preset fork)
      (some (maxAttesters preset fork))
  /-- What the validators vote for. -/
  data : AttestationData
  /-- Before PQ: the aggregate signature of those validators. -/
  signature : Until .pq fork BLSSignature
  /-- From PQ: the STARK proof of the signatures of those validators. -/
  proof : Since .pq fork (AttestationProof preset)

namespace IndexedAttestation

/-- The names of the fields of an indexed attestation at a fork, in their order. -/
def names (fork : Fork) : List String :=
  ["attesting_indices", "data"] ++ untilNames .pq fork ["signature"] ++
    sinceNames .pq fork ["proof"]

/-- From Gloas: the layout of an indexed attestation.

Before PQ it has three places, and from PQ four, the third of them empty.

The Gloas beacon chain specification gives the layout before PQ, §IndexedAttestation. -/
def activeFields (fork : Fork) : List Bool :=
  if .pq ≤ fork then [true, true, false, true] else [true, true, true]

instance {preset : Preset} {fork : Fork} : SszType (IndexedAttestation preset fork) :=
  .forkContainer .glamsterdam fork (activeFields fork) (names fork)
    (fun a => (a.attestingIndices, a.data, a.signature, a.proof))
    (fun (attestingIndices, data, signature, proof) => { attestingIndices, data, signature, proof })
end IndexedAttestation

/-- Evidence that validators signed two attestations that Casper FFG forbids together. -/
structure AttesterSlashing (preset : Preset) (fork : Fork) where
  /-- The first attestation. -/
  attestation1 : IndexedAttestation preset fork
  /-- The second attestation. -/
  attestation2 : IndexedAttestation preset fork

instance {preset : Preset} {fork : Fork} : SszType (AttesterSlashing preset fork) :=
  .container ["attestation_1", "attestation_2"] (fun s => (s.attestation1, s.attestation2))
    (fun (attestation1, attestation2) => { attestation1, attestation2 })

/-- An aggregate that an aggregator publishes, with the proof that goes with it.

Before PQ the proof is a selection proof, a signature of the slot that selects the aggregator.

From PQ an aggregation committee selects the aggregators, so the selection proof goes away.

The aggregate then carries no signature, and a STARK proof shows the signatures of its attesters.

[EIP-8530][eip-8530] specifies the change.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
structure AggregateAndProof (preset : Preset) (fork : Fork) where
  /-- The aggregator. -/
  aggregatorIndex : ValidatorIndex
  /-- The aggregate attestation. -/
  aggregate : Attestation preset fork
  /-- Before PQ: the signature of the slot by the aggregator, which shows that it was selected. -/
  selectionProof : Until .pq fork BLSSignature
  /-- From PQ: the STARK proof of the signatures of the attesters of the aggregate. -/
  proof : Since .pq fork (AttestationProof preset)

namespace AggregateAndProof

/-- The names of the fields of an aggregate and proof at a fork, in their order. -/
def names (fork : Fork) : List String :=
  ["aggregator_index", "aggregate"] ++ untilNames .pq fork ["selection_proof"] ++
    sinceNames .pq fork ["proof"]

instance {preset : Preset} {fork : Fork} : SszType (AggregateAndProof preset fork) :=
  .container (names fork)
    (fun a => (a.aggregatorIndex, a.aggregate, a.selectionProof, a.proof))
    (fun (aggregatorIndex, aggregate, selectionProof, proof) =>
      { aggregatorIndex, aggregate, selectionProof, proof })

end AggregateAndProof

/-- An aggregate and its proof, with the signature of the aggregator.

The signature is BLS before PQ, and leanXMSS from PQ, as [EIP-8530][eip-8530] specifies.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/
structure SignedAggregateAndProof (preset : Preset) (fork : Fork) where
  /-- The aggregate and its proof. -/
  message : AggregateAndProof preset fork
  /-- Before PQ: the BLS signature of the message by the aggregator. -/
  signature : Until .pq fork BLSSignature
  /-- From PQ: the leanXMSS signature of the message by the aggregator. -/
  xmssSignature : Since .pq fork XMSSSignature

instance {preset : Preset} {fork : Fork} : SszType (SignedAggregateAndProof preset fork) :=
  .container ["message", "signature"] (fun s => (s.message, s.signature, s.xmssSignature))
    (fun (message, signature, xmssSignature) => { message, signature, xmssSignature })

/-- From Gloas: an attestation of Fulu in its Gloas form, with the same bits and fields. -/
def Attestation.upgradeToGloas {preset : Preset} (pre : Attestation preset .fusaka) :
    Attestation preset .glamsterdam where
  -- Fulu and Gloas share the limit on the bits.
  aggregationBits := ⟨pre.aggregationBits.bits,
    withinBound_forkLimit_same pre.aggregationBits.size_le_limit⟩
  data := pre.data
  signature := fun _ => pre.signature (by decide)
  committeeBits := fun _ => pre.committeeBits (by decide)

/-- From Gloas: an indexed attestation of Fulu in its Gloas form, with the same indices. -/
def IndexedAttestation.upgradeToGloas {preset : Preset} (pre : IndexedAttestation preset .fusaka) :
    IndexedAttestation preset .glamsterdam where
  -- Fulu and Gloas share the limit on the indices.
  attestingIndices := ⟨pre.attestingIndices.data,
    withinBound_forkLimit_same pre.attestingIndices.size_le_limit⟩
  data := pre.data
  signature := fun _ => pre.signature (by decide)
  proof := fun later => absurd later (by decide)

/-- From Gloas: an attester slashing of Fulu in its Gloas form. -/
def AttesterSlashing.upgradeToGloas {preset : Preset} (pre : AttesterSlashing preset .fusaka) :
    AttesterSlashing preset .glamsterdam where
  attestation1 := pre.attestation1.upgradeToGloas
  attestation2 := pre.attestation2.upgradeToGloas

/-- From Electra: the vote of one validator, as it travels before aggregation.

The signature is BLS before PQ, and leanXMSS from PQ, as [EIP-8530][eip-8530] specifies.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/
structure SingleAttestation (fork : Fork) where
  /-- The committee of the validator. -/
  committeeIndex : CommitteeIndex
  /-- The validator. -/
  attesterIndex : ValidatorIndex
  /-- What the validator votes for. -/
  data : AttestationData
  /-- Before PQ: the BLS signature of the validator. -/
  signature : Until .pq fork BLSSignature
  /-- From PQ: the leanXMSS signature of the validator. -/
  xmssSignature : Since .pq fork XMSSSignature
  deriving DecidableEq

instance {fork : Fork} : SszType (SingleAttestation fork) :=
  .container ["committee_index", "attester_index", "data", "signature"]
    (fun a => (a.committeeIndex, a.attesterIndex, a.data, a.signature, a.xmssSignature))
    (fun (committeeIndex, attesterIndex, data, signature, xmssSignature) =>
      { committeeIndex, attesterIndex, data, signature, xmssSignature })

end EthLib.Consensus
