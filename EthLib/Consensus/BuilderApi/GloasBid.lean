module

public import EthLib.Consensus.BuilderApi
public import EthLib.Consensus.Builders
public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.Transition.Payload
public import EthLib.Consensus.Containers.ProposerPreferences

/-!
# `Consensus.BuilderApi.GloasBid`

From Gloas, a proposer asks a builder for a bid with a request that names the parent block.

The builder serves the request only when six rules hold.

The proposer checks a bid it fetched with thirteen rules, then with the signature of the builder.

These are not the rules of gossip: the proposer reads its own state and the parent it requested.

Both read the preferences of a proposer by slot and by the dependent root of its shuffling.

The proposer's cap on the execution payment limits how much of it counts in the value of a bid.

It is not a rule of validity.

The [builder specification] gives the builder's rules, and its [validator document] the proposer's.

[builder specification]: https://github.com/ethereum/builder-specs/blob/4dc458ecd9febd1ec5b8e2f45a325aac1d493a8e/specs/gloas/builder.md#bidding
[validator document]: https://github.com/ethereum/builder-specs/blob/4dc458ecd9febd1ec5b8e2f45a325aac1d493a8e/specs/gloas/validator.md#validating-a-signedexecutionpayloadbid
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- From Gloas: whether a block hash is that of the parent with its payload, or without it. -/
def isParentBlockHash (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (parentHash : Hash32) : Bool :=
  -- The parent with its payload, by the latest bid of the state.
  --
  -- Or the parent without it, by the latest block hash of the state.
  parentHash == (state.latestExecutionPayloadBid gloas).blockHash ||
    parentHash == state.latestBlockHash gloas

/-- From Gloas: whether a builder serves a request for a bid.

The rules run in the order of the source, and the first that fails gives false. -/
def isEligibleForBidGloas (store : Store preset) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (preferences : Slot × Root → Option ProposerPreferences)
    (slot : Slot) (parentHash : Hash32) (parentRoot : Root) (pubkey : BLSPubkey) :
    Except ForkChoiceError Bool := do
  -- The state is the builder's state, transitioned to the slot of the request.
  --
  -- The preferences are those that the builder knows, by proposal slot and dependent root.
  --
  -- A proposer, a validator, a dependent root or a header root that cannot be read is an error.
  --
  -- The source asserts each rule, and EthLib gives false for a failed one, as before Gloas.
  --
  -- The slot of the request is the slot of the state.
  if slot ≠ state.slot then return false
  -- The key is that of the proposer of the slot.
  let index ← (getBeaconProposerIndex state).mapError .accessor
  let proposer ← (getValidator state index).mapError .accessor
  if proposer.pubkey ≠ pubkey then return false
  -- The proposer is active in the current epoch.
  if !isActiveValidator proposer (getCurrentEpoch state) then return false
  -- The builder knows preferences for the slot and the dependent root of its epoch.
  --
  -- That root is on the chain of the parent root of the request.
  let dependentRoot ←
    store.getShufflingDependentRoot fork parentRoot (computeEpochAtSlot preset slot)
  if (preferences (slot, dependentRoot)).isNone then return false
  -- The proposer may build on the parent with its payload or without it, so both are allowed.
  if !isParentBlockHash state gloas parentHash then return false
  -- The parent root is the root of the latest block header of the state.
  return parentRoot == (← (SszType.hashTreeRoot state.latestBlockHeader).mapError .ssz)

/-- Why a proposer refuses a bid it fetched from a builder. -/
inductive ValidateBidError where
  /-- The builder of the bid, whose index the error gives, is not active. -/
  | inactiveBuilder (builderIndex : BuilderIndex)
  /-- The builder of the bid is not a payload builder.

  The error gives the index of the builder, then its version. -/
  | notPayloadBuilder (builderIndex : BuilderIndex) (version : UInt8)
  /-- The bid commits to more blobs than a block holds at the current epoch.

  The error gives the number of commitments, then the most blobs per block. -/
  | tooManyBlobCommitments (count limit : Nat)
  /-- The slot of the bid is not that of the state.

  The error gives the slot of the state, then the slot of the bid. -/
  | wrongSlot (expected actual : Slot)
  /-- The proposer knows no preferences for the slot of the bid and its dependent root.

  The error gives that slot, then that root. -/
  | unknownPreferences (slot : Slot) (dependentRoot : Root)
  /-- The fee recipient of the bid is not that of the proposer's preferences.

  The error gives the fee recipient of the preferences, then that of the bid. -/
  | wrongFeeRecipient (expected actual : ExecutionAddress)
  /-- The bid does not build on the parent hash that the proposer requested.

  The error gives the requested parent hash, then that of the bid. -/
  | wrongParentHash (expected actual : Hash32)
  /-- The block hash of the bid, which the error gives, is its parent hash. -/
  | repeatsParentHash (blockHash : Hash32)
  /-- The parent root of the bid is not the root of the latest block header.

  The error gives the root of that header, then the parent root of the bid. -/
  | wrongParentRoot (expected actual : Root)
  /-- The parent payload of the bid asks its builder, whose index the error gives, to exit. -/
  | parentExitsBuilder (builderIndex : BuilderIndex)
  /-- The RANDAO mix of the bid is not that of the current epoch.

  The error gives the mix of the current epoch, then that of the bid. -/
  | wrongPrevRandao (expected actual : Bytes32)
  /-- The gas limit of the bid is not the step from the parent's limit toward the target.

  The error gives the gas limit of the parent, that of the bid and the target. -/
  | incompatibleGasLimit (parentGasLimit gasLimit targetGasLimit : UInt64)
  /-- The builder cannot pay the value of the bid.

  The error gives the index of the builder and the value of the bid. -/
  | cannotCoverBid (builderIndex : BuilderIndex) (value : Gwei)
  /-- The signature does not verify under the key of the builder, whose index the error gives. -/
  | badSignature (builderIndex : BuilderIndex)
  /-- A value that the rules read cannot be computed. -/
  | fault (error : ForkChoiceError)
  deriving Repr

/-- From Gloas: whether a proposer accepts a signed bid that it fetched from a builder.

The rules run in the order of the source, so the first that fails names the error. -/
def validateBid (config : Config) (checks : SignatureChecks) (store : Store preset)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) (parentHash : Hash32)
    (preferences : Slot × Root → Option ProposerPreferences) (parentGasLimit : UInt64)
    (parentRequests : ExecutionRequests preset fork)
    (signed : SignedExecutionPayloadBid preset fork) : Except ValidateBidError Unit := do
  -- The state is that of the requested parent block, advanced to the slot of the bid.
  --
  -- The parent hash is the one that the proposer requested: the parent with or without payload.
  --
  -- The preferences are those that the proposer knows, by proposal slot and dependent root.
  --
  -- The gas limit and the requests are those of the parent payload of the bid.
  let bid := signed.message
  let lift {α : Type} (result : Except ForkChoiceError α) : Except ValidateBidError α :=
    result.mapError .fault
  -- The builder of the bid is active.
  unless ← lift ((isActiveBuilder state gloas bid.builderIndex).mapError .accessor) do
    throw (.inactiveBuilder bid.builderIndex)
  -- The builder is a payload builder, of version `PAYLOAD_BUILDER_VERSION`.
  let builder ← lift ((getBuilder state gloas bid.builderIndex).mapError .accessor)
  unless builder.version = PAYLOAD_BUILDER_VERSION do
    throw (.notPayloadBuilder bid.builderIndex builder.version)
  -- The bid commits to at most the blobs of a block, by the blob schedule at the current epoch.
  let limit := (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat
  unless bid.blobKzgCommitments.data.size ≤ limit do
    throw (.tooManyBlobCommitments bid.blobKzgCommitments.data.size limit)
  -- The slot of the bid is the slot of the state.
  unless bid.slot = state.slot do throw (.wrongSlot state.slot bid.slot)
  -- The proposer knows preferences for the slot of the bid and the dependent root of its epoch.
  --
  -- That root is on the chain of the parent root of the bid.
  let dependentRoot ← lift (store.getShufflingDependentRoot fork bid.parentBlockRoot
    (computeEpochAtSlot preset bid.slot))
  let some known := preferences (bid.slot, dependentRoot)
    | throw (.unknownPreferences bid.slot dependentRoot)
  -- The fee recipient of the bid is that of the preferences, even when the builder pays apart.
  unless bid.feeRecipient = known.feeRecipient do
    throw (.wrongFeeRecipient known.feeRecipient bid.feeRecipient)
  -- The bid builds on the parent hash that the proposer requested.
  unless bid.parentBlockHash = parentHash do
    throw (.wrongParentHash parentHash bid.parentBlockHash)
  -- The block hash of the bid differs from its parent hash, as the bid's processing requires.
  if bid.blockHash = bid.parentBlockHash then throw (.repeatsParentHash bid.blockHash)
  -- The parent root of the bid is the root of the latest block header of the state.
  let parentRoot ← lift ((SszType.hashTreeRoot state.latestBlockHeader).mapError .ssz)
  unless bid.parentBlockRoot = parentRoot do
    throw (.wrongParentRoot parentRoot bid.parentBlockRoot)
  -- On the parent with its payload, the requests of that payload do not ask the builder to exit.
  if bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash ∧
      parentRequests.exitsBuilder gloas builder then
    throw (.parentExitsBuilder bid.builderIndex)
  -- The RANDAO mix of the bid is the mix of the current epoch of the state.
  let randao ← lift ((getRandaoMix state (getCurrentEpoch state)).mapError .accessor)
  unless bid.prevRandao = randao do throw (.wrongPrevRandao randao bid.prevRandao)
  -- The gas limit of the bid moves from that of the parent payload toward the proposer's target.
  unless ← lift ((isGasLimitTargetCompatible parentGasLimit bid.gasLimit
      known.targetGasLimit).mapError .arith) do
    throw (.incompatibleGasLimit parentGasLimit bid.gasLimit known.targetGasLimit)
  -- A bid of positive value: the builder can cover that value.
  if 0 < bid.value then
    unless ← lift ((canBuilderCoverBid state gloas bid.builderIndex bid.value).mapError
        .accessor) do
      throw (.cannotCoverBid bid.builderIndex bid.value)
  -- The signature of the bid verifies under the key of its builder.
  unless ← lift ((verifyExecutionPayloadBidSignature config checks state gloas signed).mapError
      .transition) do
    throw (.badSignature bid.builderIndex)

end EthLib.Consensus.BuilderApi
