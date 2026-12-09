module

public import EthLib.Consensus.Containers.Misc

/-!
# `Consensus.Containers.InclusionList`

From Heze: the inclusion lists of [EIP-7805], which force transactions into the next payload.

In each slot a small committee of validators sends lists of transactions from the mempool.

Fork choice then extends no payload that fails these lists, so its slot can stay empty.

EIP-7805 is a Draft on 2026-11-03, so these containers can still change.

[EIP-7805]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7805.md
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

/-- From Heze: one bit for each member of an inclusion list committee, in committee order. -/
abbrev InclusionListBits (preset : Preset) :=
  Bitvector preset.INCLUSION_LIST_COMMITTEE_SIZE.toNat

/-- From Heze: the validators of the inclusion list committee of a slot, in committee order.

A validator can hold more than one seat. -/
abbrev InclusionListCommittee (preset : Preset) :=
  Vector ValidatorIndex preset.INCLUSION_LIST_COMMITTEE_SIZE.toNat

/-- From Heze: the transactions that one committee member asks the next payload to include.

[EIP-7805][eip7805-new-containers] adds it.

Its third field is the dependent root, of the block whose state fixes the committees of the slot.

[eip7805-new-containers]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7805.md#new-containers -/
structure InclusionList (preset : Preset) where
  /-- The slot of the committee. -/
  slot : Slot
  /-- The committee member that sends the list. -/
  validatorIndex : ValidatorIndex
  /-- The root of the block whose state fixes the committees of the slot. -/
  dependentRoot : Root
  /-- The transactions, each as opaque bytes.

  The list keeps the limit of the transactions of a payload, and a transaction has none. -/
  transactions :
    LimitedProgressiveList (ProgressiveList UInt8) preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat
  deriving DecidableEq

instance {preset : Preset} : SszType (InclusionList preset) :=
  .container ["slot", "validator_index", "dependent_root", "transactions"]
    (fun l => (l.slot, l.validatorIndex, l.dependentRoot, l.transactions))
    (fun (slot, validatorIndex, dependentRoot, transactions) =>
      ⟨slot, validatorIndex, dependentRoot, transactions⟩)

/-- From Heze: an inclusion list with the signature of the member that sends it. -/
structure SignedInclusionList (preset : Preset) where
  /-- The list. -/
  message : InclusionList preset
  /-- The signature of the list by the member. -/
  signature : BLSSignature
  deriving DecidableEq

instance {preset : Preset} : SszType (SignedInclusionList preset) :=
  .container ["message", "signature"] (fun s => (s.message, s.signature))
    (fun (message, signature) => ⟨message, signature⟩)

end EthLib.Consensus
