module

public import EthLib.Consensus.Containers.Misc

/-!
# `Consensus.Containers.ProposerPreferences`

From Gloas: the preferences that a proposer sends to builders before its slot.

A proposer names the address that receives the payment of the builder, and a target gas limit.

Builders read these preferences to bid for the slot.

Gossip forwards no bid for a slot whose proposer sent no preferences.

The preferences also name the block whose state fixes the proposer of the slot.

[EIP-7732] adds these containers; on 2026-11-03 the EIP was in Last Call.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#p2p-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

/-- The fee recipient and the target gas limit that a proposer asks for at a slot. -/
structure ProposerPreferences where
  /-- The root of the block whose state fixes the proposer of the slot. -/
  dependentRoot : Root
  /-- The slot of the proposal. -/
  proposalSlot : Slot
  /-- The proposer. -/
  validatorIndex : ValidatorIndex
  /-- The address that receives the payment of the builder. -/
  feeRecipient : ExecutionAddress
  /-- The gas limit that the proposer asks the payload to move toward. -/
  targetGasLimit : UInt64
  deriving DecidableEq

instance : SszType ProposerPreferences :=
  .container
    ["dependent_root", "proposal_slot", "validator_index", "fee_recipient", "target_gas_limit"]
    (fun p => (p.dependentRoot, p.proposalSlot, p.validatorIndex, p.feeRecipient,
      p.targetGasLimit))
    (fun (dependentRoot, proposalSlot, validatorIndex, feeRecipient, targetGasLimit) =>
      { dependentRoot, proposalSlot, validatorIndex, feeRecipient, targetGasLimit })

/-- Preferences with the signature of their proposer.

The signature is BLS before PQ, and leanXMSS from PQ, as [EIP-8530][eip-8530] specifies.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/
structure SignedProposerPreferences (fork : Fork) where
  /-- The preferences. -/
  message : ProposerPreferences
  /-- Before PQ: the BLS signature of the preferences by the proposer. -/
  signature : Until .pq fork BLSSignature
  /-- From PQ: the leanXMSS signature of the preferences by the proposer. -/
  xmssSignature : Since .pq fork XMSSSignature
  deriving DecidableEq

instance {fork : Fork} : SszType (SignedProposerPreferences fork) :=
  .container ["message", "signature"] (fun s => (s.message, s.signature, s.xmssSignature))
    (fun (message, signature, xmssSignature) => { message, signature, xmssSignature })

end EthLib.Consensus
