module

public import EthLib.Base.Uint64

/-!
# `Networking.Gossip.Parameters`

The parameters of gossip on the consensus layer.

The gossip subnets and the node record both read them, so they are defined once, here.
-/

@[expose] public section

namespace EthLib.Networking.Gossip

/-- The parameters of the attestation subnets that a node subscribes to and announces.

They come from a configuration of the consensus layer, and each has its name there.

The names are those of §Configs of the Phase 0 networking specification. -/
structure SubnetParameters where
  /-- The number of epochs that a subscription to a subnet lasts.

  The Phase 0 networking specification sets it to `2^8`.

  See §Consensus-layer network interaction domains, Configs. -/
  EPOCHS_PER_SUBNET_SUBSCRIPTION : UInt64
  /-- The number of long-lived subnets that a node subscribes to.

  The Phase 0 networking specification sets it to `2`.

  See §Consensus-layer network interaction domains, Configs. -/
  SUBNETS_PER_NODE : UInt64
  /-- The number of attestation subnets.

  The Phase 0 networking specification sets it to `2^6`.

  See §Consensus-layer network interaction domains, Configs. -/
  ATTESTATION_SUBNET_COUNT : UInt64
  /-- The number of extra bits of a node ID that choose its subnets.

  The Phase 0 networking specification sets it to `0`.

  See §Consensus-layer network interaction domains, Configs. -/
  ATTESTATION_SUBNET_EXTRA_BITS : UInt64
  deriving DecidableEq, Repr

/-- The gossipsub parameters of the consensus layer, with times in milliseconds or seconds. -/
structure GossipsubParameters where
  /-- The target number of peers in the mesh of a topic. -/
  D : Nat
  /-- The fewest peers in the mesh of a topic before a node adds more. -/
  D_low : Nat
  /-- The most peers in the mesh of a topic before a node prunes some. -/
  D_high : Nat
  /-- The number of peers outside the mesh that a node tells of the messages it has. -/
  D_lazy : Nat
  /-- The time between two heartbeats, in milliseconds. -/
  heartbeat_interval_ms : Nat
  /-- How long a node keeps the peers of a topic it publishes to without joining, in seconds. -/
  fanout_ttl : Nat
  /-- The number of heartbeat windows for which a node keeps whole messages. -/
  mcache_len : Nat
  /-- The number of recent heartbeat windows whose messages a node tells peers of. -/
  mcache_gossip : Nat
  /-- How long a node keeps the ID of a message it has seen, in seconds. -/
  seen_ttl : Nat
  deriving DecidableEq, Repr

/--
The gossipsub parameters, given the slot duration in milliseconds and the slots per epoch.

Their names are those of the Parameters section of gossipsub v1.0, with the heartbeat in ms:
<https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.0.md#parameters>

The Phase 0 networking specification sets the values, and some differ from the defaults there.

See §The gossip domain: gossipsub, Gossipsub Parameters.
-/
def gossipsubParameters (slotDurationMs slotsPerEpoch : UInt64) :
    Except Base.ArithError GossipsubParameters := do
  -- The parameters are fixed, except the lifetime of seen message IDs.
  --
  -- That lifetime is two epochs, so it follows the slot duration and the slots per epoch.
  --
  -- Two epochs in milliseconds: the slot duration times the slots per epoch, times 2.
  --
  -- The slot duration and the slots per epoch are 64-bit configuration values.
  --
  -- So two epochs in milliseconds must fit 64 bits, and an overflow is an error.
  let epochMs ← Base.Uint64.mulChecked slotDurationMs slotsPerEpoch
  let twoEpochsMs ← Base.Uint64.mulChecked epochMs 2
  return {
    -- Each value below is the one that the Phase 0 networking specification lists.
    --
    -- The mesh degree: a target of 8 peers per topic, kept between 6 and 12.
    D := 8
    D_low := 6
    D_high := 12
    -- Gossip goes to 6 peers outside the mesh.
    D_lazy := 6
    -- A heartbeat every 0.7 seconds, written in milliseconds so that it is an integer.
    heartbeat_interval_ms := 700
    -- The fanout of a topic lasts 60 seconds.
    fanout_ttl := 60
    -- Whole messages are kept for 6 heartbeat windows, and the IDs of the last 3 are gossiped.
    mcache_len := 6
    mcache_gossip := 3
    -- The seen time to live: two epochs in whole seconds, with the remainder dropped.
    seen_ttl := (twoEpochsMs / 1000).toNat }

end EthLib.Networking.Gossip
