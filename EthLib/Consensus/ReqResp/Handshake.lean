module

public import EthLib.Consensus.ForkChoice.Store
public import EthLib.Consensus.ReqResp.Messages

/-!
# `Consensus.ReqResp.Handshake`

What a node does with the status of a peer after the status handshake of the Phase 0 network.

It disconnects a peer on another fork, or whose finalized checkpoint is not in its own chain.

It checks only its chain up to its own finalized checkpoint, so it keeps a peer it cannot judge.
-/

@[expose] public section

namespace EthLib.Consensus

/-- What a node does with a peer after the status handshake. -/
inductive StatusVerdict where
  /-- The node keeps the peer. -/
  | keep
  /-- The peer is on another fork: its fork digest is not the local one. -/
  | otherFork
  /-- The local chain has another block at the finalized epoch of the peer: this one. -/
  | otherFinalized (localRoot : Root)
  deriving DecidableEq, Repr

variable {preset : Preset} {fork : Base.Fork}

/-- What a node does with the status of a peer, from its fork digest and its fork choice store.

The local chain is the chain of the finalized block of the store, under the rules of `storeFork`. -/
def statusVerdict (storeFork : Base.Fork) (localDigest : ForkDigest) (store : Store preset)
    (peer : Status fork) : Except ForkChoiceError StatusVerdict := do
  -- A peer with another fork digest is on another fork.
  if peer.forkDigest ≠ localDigest then return .otherFork
  -- A checkpoint after the local finalized epoch is not yet in the local finalized chain.
  if store.finalizedCheckpoint.epoch < peer.finalizedEpoch then return .keep
  -- At the genesis epoch, a peer sends the zero root for the genesis checkpoint.
  if peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH then return .keep
  -- The local block at the epoch is the ancestor of the finalized block at its first slot.
  --
  -- The weak subjectivity check of a synced store reads the same block.
  match store.getCheckpointBlock storeFork store.finalizedCheckpoint.root peer.finalizedEpoch with
  | .ok root => return if root = peer.finalizedRoot then .keep else .otherFinalized root
  | .error (.unknownBlock missing) =>
    -- A store without its own finalized block is malformed.
    if missing = store.finalizedCheckpoint.root then throw (.unknownBlock missing)
    -- A node that does not hold an older block cannot tell the chains apart, so it keeps the peer.
    else return .keep
  | .error e => throw e

/-- Whether a node should request blocks from a peer, once the handshake keeps it.

It should when its finalized epoch is lower, or the epochs are equal and its head slot is lower. -/
def shouldSyncFrom {ownFork : Base.Fork} (own : Status ownFork) (peer : Status fork) : Bool :=
  own.finalizedEpoch < peer.finalizedEpoch ||
    (own.finalizedEpoch == peer.finalizedEpoch && own.headSlot < peer.headSlot)

end EthLib.Consensus
