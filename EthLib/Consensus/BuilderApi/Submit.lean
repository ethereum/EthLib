module

public import EthLib.Consensus.BuilderApi
public import EthLib.Consensus.Transition.StateTransition

/-!
# `Consensus.BuilderApi.Submit`

The answer of a builder to the block that a proposer submits once its bid has won.

From Bellatrix to Fulu the proposer submits the blinded block that it signed.

The builder answers a success when the block is valid, and 400 otherwise.

One endpoint answers 200 with the payload, and a second answers 202 and publishes the block.

From Gloas the proposer submits its full signed block, since its payload is no longer in the block.

That [endpoint][full block endpoint] answers 202 when the block is valid, and 400 otherwise.

The signature checks are an argument, and the source asks for BLS checks, which the export uses.

The transition checks the signature of the proposer, which the [builder specification] asks for.

[builder specification]: https://github.com/ethereum/builder-specs/blob/bbd815eb08587ad382c0effb87705030b87854da/specs/bellatrix/builder.md#blinded-block-processing
[full block endpoint]: https://github.com/ethereum/builder-specs/blob/bbd815eb08587ad382c0effb87705030b87854da/apis/builder/beacon_blocks.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base

variable {preset : Preset} {fork : Fork}

/-- The two endpoints that take a signed blinded block.

[`blinded_blocks.yaml`][v1] answers 200 with the payload.

[`blinded_blocks_v2.yaml`][v2] answers 202, and the builder publishes the block itself.

[v1]: https://github.com/ethereum/builder-specs/blob/bbd815eb08587ad382c0effb87705030b87854da/apis/builder/blinded_blocks.yaml
[v2]: https://github.com/ethereum/builder-specs/blob/bbd815eb08587ad382c0effb87705030b87854da/apis/builder/blinded_blocks_v2.yaml
-/
inductive SubmitVersion where
  /-- The first endpoint, which answers with the payload. -/
  | v1
  /-- The second endpoint, which publishes the block. -/
  | v2
  deriving DecidableEq, Repr

/-- The status of a success at an endpoint: 200 for the first, 202 for the second. -/
def SubmitVersion.success : SubmitVersion → Nat
  | .v1 => 200
  | .v2 => 202

/-- Whether a signed blinded block is valid for a builder.

It must unblind with the builder's payload into a full block.

That block must pass the state transition from the builder's state, under the given checks. -/
def ValidBlindedBlock (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (range : HasBuilderApi fork) (payload : ExecutionPayload preset fork)
    (signed : SignedBlindedBeaconBlock preset fork) : Prop :=
  ∃ full, signed.unblind range payload = .ok full ∧
    ∃ post, stateTransition config checks engine state full = .ok post

/-- Whether the slot of a block gives the timestamp of its payload, from the time of genesis.

Before Capella an empty payload may not run, so it passes at any slot.

The transition checks the same time once the payload runs. -/
def payloadTimeMatches (config : Config) (state : BeaconState preset fork)
    (range : HasBuilderApi fork) (block : BeaconBlock preset fork) : Bool :=
  let payload := block.body.executionPayload range
  -- Before Capella, the empty payload runs only once the merge is past, so it is not checked.
  (decide (fork < .shapella) && payload == .empty preset fork) ||
    -- Otherwise its timestamp is the time of the slot of the block.
    match computeTimeAtSlot config state.genesisTime block.slot with
    | .ok time => decide (payload.timestamp = time)
    | .error _ => false

/-- From Bellatrix to Fulu: the status of a request that submits a signed blinded block.

It is the success of the endpoint when the block is valid for the builder, and 400 otherwise. -/
def submitBlindedBlockStatus (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (range : HasBuilderApi fork) (payload : ExecutionPayload preset fork)
    (signed : SignedBlindedBeaconBlock preset fork) (version : SubmitVersion) : Nat :=
  match signed.unblind range payload with
  -- The source does not say what a builder answers for a header that is not that of its payload.
  --
  -- Such a block does not unblind, so EthLib holds it invalid, with 400.
  | .error _ => 400
  | .ok full =>
    -- A slot that does not give the timestamp of the payload fails the transition.
    --
    -- Checked first, it bounds the slots that the transition runs to those of the bid.
    --
    -- That holds for a positive slot duration, and before Capella for a payload that is not empty.
    if payloadTimeMatches config state range full.message then
      -- The block is valid by the rules of consensus, and signed by the expected proposer.
      --
      -- The state transition from the builder's state checks both.
      --
      -- It checks the signature on the state at the slot of the block, before the block runs.
      match stateTransition config checks engine state full with
      -- The API: the success of the endpoint for a valid block.
      | .ok _ => version.success
      -- The API: 400 for an invalid block.
      | .error _ => 400
    else 400

/-- The status of a request that submits a full signed beacon block to a builder.

It is 202 when the block passes the state transition from the builder's state, and 400 otherwise. -/
def submitSignedBlockStatus (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (signed : SignedBeaconBlock preset fork) : Nat :=
  -- From Gloas a proposer submits its full block, since its payload is no longer in the block.
  --
  -- The transition checks the signature of the proposer on the state at the slot of the block.
  --
  -- The blinded path bounds the slots to the bid, but the full block carries no payload timestamp.
  --
  -- So the transition runs every slot from the builder's state up to the slot of the block.
  match stateTransition config checks engine state signed with
  -- The API: 202 for a block valid by the rules of consensus and signed by its proposer.
  | .ok _ => 202
  -- The API: 400 for an invalid block.
  | .error _ => 400

end EthLib.Consensus.BuilderApi
