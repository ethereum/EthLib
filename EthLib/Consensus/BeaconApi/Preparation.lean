module

public import EthLib.Consensus.BeaconApi.Duties
public import EthLib.Consensus.BuilderApi.Registration
public import EthLib.Consensus.Gossip.Attestation
public import EthLib.Consensus.HonestProposer

/-!
# `Consensus.BeaconApi.Preparation`

What a beacon node keeps or forwards when a validator client prepares the duties of its validators.

From Bellatrix, a client sets [fee recipients] and [builder registrations], deprecated from Gloas.

It also makes [committee subscriptions] and [sync committee subscriptions].

A distributed validator gets combined [committee selections] and [sync committee selections].

[fee recipients]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/validator/prepare_beacon_proposer.yaml
[builder registrations]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/validator/register_validator.yaml
[committee subscriptions]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/validator/beacon_committee_subscriptions.yaml
[sync committee subscriptions]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/validator/sync_committee_subscriptions.yaml
[committee selections]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/validator/beacon_committee_selections.yaml
[sync committee selections]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/validator/sync_committee_selections.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Networking.Gossip Cryptography.Bls

variable {preset : Preset} {fork : Fork}

/-! ## Fee recipients, required before Gloas and optional from Gloas -/

/-- One entry of a request that prepares proposals: a validator index and its fee recipient. -/
structure ProposerPreparation where
  /-- The index of the validator, known or not. -/
  validatorIndex : ValidatorIndex
  /-- The address that receives the fees of the blocks of the validator. -/
  feeRecipient : ExecutionAddress
  deriving DecidableEq, Repr

/-- The number of epochs after the epoch of a request during which its fee recipient still holds.

The source says "a further two epochs" and names no constant.

A restart of the node, which also ends an entry in the source, is not modelled. -/
def preparationEpochs : Nat := 2

/-- The fee recipients that a node keeps, each with the epoch of its request. -/
structure PreparationStore where
  /-- The entries, each with the epoch of its request. -/
  entries : List (ProposerPreparation × Epoch) := []
  deriving DecidableEq, Repr

namespace PreparationStore

/-- The store after one entry of a request at an epoch: it replaces the entry of its index. -/
def insert (store : PreparationStore) (epoch : Epoch) (entry : ProposerPreparation) :
    PreparationStore :=
  ⟨(entry, epoch) :: store.entries.filter (·.1.validatorIndex ≠ entry.validatorIndex)⟩

/-- The store after a request at the current epoch of the node.

The source accepts every index, inactive or unknown, since it may become active later.

The epoch of the node never decreases, which this file assumes and does not check.

When a request names an index twice, EthLib keeps the last entry; the source gives no rule. -/
def prepare (store : PreparationStore) (epoch : Epoch) (request : List ProposerPreparation) :
    PreparationStore :=
  -- The entries in the order of the request.
  request.foldl (fun store entry => store.insert epoch entry) store

/-- The fee recipient of an index at the current epoch of the node, while its entry holds.

An entry holds from the epoch of its request through two more epochs. -/
def feeRecipient? (store : PreparationStore) (index : ValidatorIndex) (epoch : Epoch) :
    Option ExecutionAddress := do
  -- The entry of the index, if any.
  let (entry, requested) ← store.entries.find? (·.1.validatorIndex = index)
  -- The source: it persists through the epoch of the call and for a further two epochs.
  if requested.toNat ≤ epoch.toNat ∧ epoch.toNat ≤ requested.toNat + preparationEpochs then
    some entry.feeRecipient
  else none

end PreparationStore

/-! ## Builder registrations, required before Gloas and optional from Gloas -/

/-- The signed registrations that a node forwards to builders, in the order of the request.

The source forwards those of active or pending validators, and filters out the others. -/
def registrationsToForward (state : BeaconState preset fork)
    (registrations : List SignedValidatorRegistrationV1) : List SignedValidatorRegistrationV1 :=
  -- The rules of a builder that read the state: a known key, of a validator active or pending.
  registrations.filter fun signed =>
    (BuilderApi.checkRegistrationState state signed.message.pubkey).isOk

/-! ## Committee subscriptions -/

/-- One entry of a request that subscribes a validator to the subnet of its committee. -/
structure BeaconCommitteeSubscription where
  /-- The index of the validator. -/
  validatorIndex : ValidatorIndex
  /-- The index of the committee among those of its slot. -/
  committeeIndex : CommitteeIndex
  /-- The number of committees at the slot. -/
  committeesAtSlot : UInt64
  /-- The slot at which the validator attests. -/
  slot : Slot
  /-- Whether the validator aggregates the attestations of its committee. -/
  isAggregator : Bool
  deriving DecidableEq, Repr

/-- The subnet of the committee of a subscription. -/
def BeaconCommitteeSubscription.subnet (preset : Preset) (config : Config)
    (subscription : BeaconCommitteeSubscription) : Except (SubnetError ShuffleError) SubnetID :=
  -- The subnet of the attestations of that committee at that slot.
  --
  -- The attestation subnet rule does not check the committee index against the committee count.
  --
  -- So an index at or above the count is accepted, as the source gives no rule for it.
  --
  -- The count of subnets is that of the fork of the epoch of the slot, under the configuration.
  computeSubnetForAttestation preset config
    (config.consensusForkAtEpoch (computeEpochAtSlot preset subscription.slot))
    subscription.committeesAtSlot subscription.slot subscription.committeeIndex

/-- The subnets that a node joins to aggregate, each with the slot of its duty, in order.

An aggregator makes the node subscribe to the subnet and aggregate what it receives there.

Any entry whose subnet cannot be computed gives code 400, as for a sync committee subscription. -/
def aggregationSubnets (preset : Preset) (config : Config)
    (subscriptions : List BeaconCommitteeSubscription) :
    Except ErrorMessage (List (SubnetID × Slot)) := do
  -- The source: the node searches for peers on the subnet of every entry, so each needs one.
  let subnets ← subscriptions.mapM fun subscription =>
    match subscription.subnet preset config with
    | .ok subnet => .ok (subnet, subscription)
    -- EthLib's choice: the source gives no rule for a subnet that cannot be computed.
    | .error _ =>
      .error {
        code := 400
        message := "the subnet of a subscription cannot be computed"
        stacktraces := none }
  -- Only the entries of aggregators.
  return (subnets.filter (·.2.isAggregator)).map fun (subnet, subscription) =>
    (subnet, subscription.slot)

/-- The validators that subscribed, each once, in the order of their first entry. -/
def subscribedValidators (subscriptions : List BeaconCommitteeSubscription) :
    List ValidatorIndex :=
  -- A validator with several duties counts once.
  (subscriptions.map (·.validatorIndex)).eraseDups

/-- From Fulu: the custody group count of a node, from all the subscriptions it received.

The source asks the node to count the validators that sent subscriptions as attached to it.

The state is the latest finalized state of the node. -/
def subscriptionsCustodyRequirement (config : Config) (state : BeaconState preset fork)
    (subscriptions : List BeaconCommitteeSubscription) : Except ProposerError UInt64 :=
  match subscribedValidators subscriptions with
  -- A node with no attached validator keeps the custody requirement of every node.
  | [] => .ok config.CUSTODY_REQUIREMENT
  -- Else the requirement of the validators attached to the node.
  | validators => getValidatorsCustodyRequirement config state validators

/-! ## Sync committee subscriptions -/

/-- From Altair: one entry of a request that subscribes a validator to sync committee subnets. -/
structure SyncCommitteeSubscription where
  /-- The index of the validator. -/
  validatorIndex : ValidatorIndex
  /-- The seats of the validator in the sync committee. -/
  syncCommitteeIndices : List UInt64
  /-- The first epoch at which the subscription stops. -/
  untilEpoch : Epoch
  deriving DecidableEq, Repr

/-- From Altair: the subnets of a sync committee subscription at an epoch, each once.

The subscription holds before its end epoch, which the source excludes.

EthLib refuses a seat outside the committee with code 400; the source gives no rule.

A seat outside the committee is refused even when the subscription has ended. -/
def SyncCommitteeSubscription.subnetsAt (preset : Preset)
    (subscription : SyncCommitteeSubscription) (epoch : Epoch) :
    Except ErrorMessage (List SubnetID) :=
  -- Each seat must be below the size of the committee.
  if subscription.syncCommitteeIndices.any (preset.SYNC_COMMITTEE_SIZE ≤ ·) then
    .error { code := 400
             message := "a sync committee index is outside the committee"
             stacktraces := none }
  -- None from the last epoch on.
  else if subscription.untilEpoch ≤ epoch then .ok []
  -- Each seat gives the subnet of its subcommittee, as in the sync committee gossip.
  else .ok (subscription.syncCommitteeIndices.map fun seat =>
    syncSubnetOfSeat preset seat.toNat).eraseDups

/-! ## Selections of a distributed validator

A distributed validator middleware answers these endpoints, and a beacon node may answer 501.

This section models the validator client: its request, and what it reads from the answer. -/

/-- A selection proof of a validator for its attestation slot. -/
structure BeaconCommitteeSelection where
  /-- The index of the validator. -/
  validatorIndex : ValidatorIndex
  /-- The slot at which the validator attests. -/
  slot : Slot
  /-- The signature of the slot by the validator. -/
  selectionProof : BLSSignature
  deriving DecidableEq, Repr

/-- From Altair: a selection proof of a validator for a sync committee slot. -/
structure SyncCommitteeSelection where
  /-- The index of the validator. -/
  validatorIndex : ValidatorIndex
  /-- The slot at which the validator contributes. -/
  slot : Slot
  /-- The index of the subcommittee of the validator. -/
  subcommitteeIndex : UInt64
  /-- The signature of the slot and subcommittee by the validator. -/
  selectionProof : BLSSignature
  deriving DecidableEq, Repr

/-- The attester duties that aggregate, from the combined selection proofs of the duties.

A distributed validator learns its combined proofs only from the answer of its middleware.

A duty without a proof of its validator and slot does not aggregate. -/
def aggregatingDuties (duties : List AttesterDuty) (selections : List BeaconCommitteeSelection) :
    List AttesterDuty :=
  duties.filter fun duty =>
    -- The combined proof of the validator at the slot of the duty.
    --
    -- EthLib reads the first such selection; the source gives no rule for a repeated one.
    match selections.find? fun s => s.validatorIndex = duty.validatorIndex ∧ s.slot = duty.slot with
    | none => false
    -- The proof makes the validator an aggregator, by the size of its committee.
    | some selection => isAggregator duty.committeeLength.toNat selection.selectionProof

/-- From Altair: whether a sync selection request holds only selections for the current slot. -/
def syncSelectionsForSlot (slot : Slot) (request : List SyncCommitteeSelection) : Bool :=
  -- The source: the request must only contain selections for the current slot.
  request.all (·.slot == slot)

/-- From Altair: whether an answer gives one selection for each selection of the request, in order.

Each answer names the validator, the slot and the subcommittee of its request entry. -/
def syncSelectionsAnswerMatches (request answer : List SyncCommitteeSelection) : Bool :=
  -- The source: one aggregated selection for each selection in the request, in the same order.
  request.length == answer.length && (request.zip answer).all fun (asked, given) =>
    asked.validatorIndex == given.validatorIndex && asked.slot == given.slot &&
      asked.subcommitteeIndex == given.subcommitteeIndex

/-- From Altair: the combined sync selections that make their validators aggregators.

A distributed validator learns them only from the answer of its middleware, kept in its order. -/
def syncAggregatingSelections (preset : Preset) (selections : List SyncCommitteeSelection) :
    List SyncCommitteeSelection :=
  -- The proof makes the validator an aggregator of its subcommittee.
  selections.filter fun selection => isSyncCommitteeAggregator preset selection.selectionProof

end EthLib.Consensus.BeaconApi
