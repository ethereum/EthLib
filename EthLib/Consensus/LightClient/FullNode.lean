module

public import EthLib.Consensus.Containers.Block
public import EthLib.Consensus.LightClient.Branch
public import EthLib.Consensus.LightClient.Upgrade

/-!
# `Consensus.LightClient.FullNode`

A full node derives the data of the light client from its blocks and their post states.

A header of the light client comes from a block alone.

From Capella, it also carries the header of the execution payload, with its branch to the body root.

From Gloas, it carries the parent execution block hash from the bid instead, with its branch.

A bootstrap comes from a block and its post state, which proves the current sync committee.

An update comes from a block, its parent and the post state of the parent.

The block carries the signature of the sync committee on its parent, the attested block.

The state of the attested block proves the next sync committee and the finalized checkpoint.

The finality update and the optimistic update keep parts of an update.

Of the updates that it derives, a full node serves the best one of each sync committee period.

Two updates of different forks are ranked with the older one upgraded, and each is kept as it is.

These rules hold from Altair, as the sync protocol does, but a finalized block can be of Phase 0.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

open LightClientError (liftRoot specifiedFork)

variable {preset : Preset} {fork : Fork}

/-- The light client header of a block.

A block of Phase 0 has one too, but the header check rejects a header of Phase 0. -/
def blockToLightClientHeader (config : Config) (block : SignedBeaconBlock preset fork) :
    Except LightClientError (LightClientHeader preset fork) := do
  let message := block.message
  -- Let `e` be the epoch of the slot of the block.
  let epoch := computeEpochAtSlot preset message.slot
  -- The beacon header of the block, with the root of its body.
  let beacon : BeaconBlockHeader :=
    { slot := message.slot
      proposerIndex := message.proposerIndex
      parentRoot := message.parentRoot
      stateRoot := message.stateRoot
      bodyRoot := ← liftRoot (SszType.hashTreeRoot message.body) }
  if gloas : .glamsterdam ≤ fork then
    -- From Gloas, the parent block hash of the bid of the block.
    --
    -- Its branch proves it at `EXECUTION_BLOCK_HASH_GINDEX_GLOAS` of the body.
    let bid := (message.body.signedExecutionPayloadBid gloas).message
    let branch ← branchVector _
      (← liftRoot (computeMerkleProof message.body EXECUTION_BLOCK_HASH_GINDEX_GLOAS))
    return {
      beacon
      execution := fun during => absurd gloas (Nat.not_le_of_lt during.2)
      executionBlockHash := fun _ => bid.parentBlockHash
      executionBranch := fun _ => branch }
  else if before : ¬.shapella ≤ fork then
    -- Before Capella, the beacon header alone.
    return {
      beacon
      execution := fun during => absurd during.1 before
      executionBlockHash := fun later => absurd later gloas
      executionBranch := fun later => absurd later before }
  else if epoch < config.CAPELLA_FORK_EPOCH then
    -- From Capella to Fulu, a block with `e < CAPELLA_FORK_EPOCH` gives the empty execution header.
    --
    -- Its branch is all zeros.
    return {
      beacon
      execution := fun _ => ExecutionPayloadHeader.empty preset fork
      executionBlockHash := fun later => absurd later gloas
      executionBranch := fun _ => Vector.replicate _ ZERO_HASH }
  else
    -- Otherwise the header of the execution payload of the block.
    let payload := message.body.executionPayload
      ⟨Nat.le_trans (by decide) (Classical.not_not.mp before), Nat.lt_of_not_le gloas⟩
    let header ← liftRoot payload.header
    -- A block with `e < DENEB_FORK_EPOCH` gives 0 blob gas used and 0 excess blob gas.
    --
    -- These two fields exist from Deneb only.
    let header := if epoch < config.DENEB_FORK_EPOCH then
      { header with blobGasUsed := fun _ => 0, excessBlobGas := fun _ => 0 }
    else header
    -- The branch proves the payload at `EXECUTION_PAYLOAD_GINDEX` of the body.
    let branch ← branchVector _
      (← liftRoot (computeMerkleProof message.body EXECUTION_PAYLOAD_GINDEX))
    return {
      beacon
      execution := fun _ => header
      executionBlockHash := fun later => absurd later gloas
      executionBranch := fun _ => branch }

/-- The header of the block whose post state is given, with the root of that state. -/
def BeaconState.blockHeader (state : BeaconState preset fork) :
    Except LightClientError BeaconBlockHeader := do
  -- The latest block header, with the root of the state as its state root.
  return { state.latestBlockHeader with stateRoot := ← liftRoot (SszType.hashTreeRoot state) }

/-- The bootstrap of a block, from its post state. -/
def createLightClientBootstrap (config : Config) (state : BeaconState preset fork)
    (block : SignedBeaconBlock preset fork) :
    Except LightClientError (LightClientBootstrap preset fork) := do
  -- The fork is from Altair.
  let ⟨altair⟩ ← specifiedFork fork
  -- The epoch of the slot of the state is at least `ALTAIR_FORK_EPOCH`.
  ensure (computeEpochAtSlot preset state.slot ≥ config.ALTAIR_FORK_EPOCH)
    (.beforeAltair (computeEpochAtSlot preset state.slot) config.ALTAIR_FORK_EPOCH)
  -- The state is at the slot of its latest block header.
  ensure (state.slot = state.latestBlockHeader.slot)
    (.stateNotAtBlock state.slot state.latestBlockHeader.slot)
  -- That header, with the root of the state, has the root of the block.
  let stateBlockRoot ← liftRoot (SszType.hashTreeRoot (← state.blockHeader))
  let blockRoot ← liftRoot (SszType.hashTreeRoot block.message)
  ensure (stateBlockRoot = blockRoot) (.stateNotOfBlock stateBlockRoot blockRoot)
  -- The index of the current sync committee, at the fork of the slot of the state.
  let gindex ← currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
    state.slot
  -- The header of the block, and the current sync committee of the state with its branch.
  return {
    header := ← blockToLightClientHeader config block
    currentSyncCommittee := (state.currentSyncCommittee altair).value
    currentSyncCommitteeBranch := ← branchVector _ (← liftRoot (computeMerkleProof state gindex)) }

/-- The update that a block gives, from the block, its parent and their post states.

The update is of the fork of the attested block, which the block may follow across a fork epoch.

The finalized block may be of an earlier fork, Phase 0 included. -/
def createLightClientUpdate (config : Config) {signatureFork finalizedFork : Fork}
    (state : BeaconState preset signatureFork) (block : SignedBeaconBlock preset signatureFork)
    (attestedState : BeaconState preset fork) (attestedBlock : SignedBeaconBlock preset fork)
    (finalizedBlock : Option (SignedBeaconBlock preset finalizedFork))
    (finalizedEarlier : finalizedFork ≤ fork) :
    Except LightClientError (LightClientUpdate preset fork) := do
  -- The forks of the attested block and of the block are from Altair.
  let ⟨altair⟩ ← specifiedFork fork
  let ⟨signatureAltair⟩ ← specifiedFork signatureFork
  -- The epoch of the slot of the attested state is at least `ALTAIR_FORK_EPOCH`.
  ensure (computeEpochAtSlot preset attestedState.slot ≥ config.ALTAIR_FORK_EPOCH)
    (.beforeAltair (computeEpochAtSlot preset attestedState.slot) config.ALTAIR_FORK_EPOCH)
  -- The sync aggregate of the block has at least `MIN_SYNC_COMMITTEE_PARTICIPANTS` participants.
  let aggregate := block.message.body.syncAggregate signatureAltair
  ensure (aggregate.participants ≥ preset.MIN_SYNC_COMMITTEE_PARTICIPANTS.toNat)
    (.tooFewParticipants aggregate.participants preset.MIN_SYNC_COMMITTEE_PARTICIPANTS.toNat)
  -- The state is at the slot of its latest block header.
  ensure (state.slot = state.latestBlockHeader.slot)
    (.stateNotAtBlock state.slot state.latestBlockHeader.slot)
  -- That header, with the root of the state, has the root of the block.
  let stateBlockRoot ← liftRoot (SszType.hashTreeRoot (← state.blockHeader))
  let blockRoot ← liftRoot (SszType.hashTreeRoot block.message)
  ensure (stateBlockRoot = blockRoot) (.stateNotOfBlock stateBlockRoot blockRoot)
  -- Let `p(s)` be the sync committee period of the slot `s`.
  let period := computeSyncCommitteePeriodAtSlot preset
  -- The attested state is at the slot of its latest block header.
  ensure (attestedState.slot = attestedState.latestBlockHeader.slot)
    (.stateNotAtBlock attestedState.slot attestedState.latestBlockHeader.slot)
  -- That header, with the root of the attested state, has the root of the attested block.
  let attestedRoot ← liftRoot (SszType.hashTreeRoot (← attestedState.blockHeader))
  let attestedBlockRoot ← liftRoot (SszType.hashTreeRoot attestedBlock.message)
  ensure (attestedRoot = attestedBlockRoot) (.stateNotOfBlock attestedRoot attestedBlockRoot)
  -- That root is the parent root of the block.
  ensure (attestedRoot = block.message.parentRoot)
    (.stateNotOfBlock attestedRoot block.message.parentRoot)
  let empty := LightClientHeader.empty preset fork
  -- Let `a` be the slot of the attested block, and `b` the slot of the block.
  --
  -- For `p(a) = p(b)`, the next sync committee of the attested state, with its branch.
  --
  -- The next committee is of use only when the committee of the attested period signs.
  --
  -- Otherwise the empty committee and a branch of zeros.
  let (nextSyncCommittee, nextSyncCommitteeBranch) ←
    if period attestedBlock.message.slot = period block.message.slot then do
      -- The index of the next sync committee, at the fork of the slot of the state.
      let gindex ← nextSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
        attestedState.slot
      pure ((attestedState.nextSyncCommittee altair).value,
        ← branchVector _ (← liftRoot (computeMerkleProof attestedState gindex)))
    else pure (SyncCommittee.empty preset, Vector.replicate _ ZERO_HASH)
  -- Without the finalized block, the empty header and a branch of zeros.
  let (finalizedHeader, finalityBranch) ← match finalizedBlock with
    | none => pure (empty, Vector.replicate _ ZERO_HASH)
    | some finalized => do
      -- Let `r` be the root of the finalized checkpoint of the attested state.
      let finalizedRoot := attestedState.finalizedCheckpoint.root
      -- For `r` other than 32 zero bytes, the finalized block gives its header.
      --
      -- The beacon header in it has the root `r`.
      let header ← if finalizedRoot ≠ ZERO_HASH then do
          let header ← blockToLightClientHeader config finalized
          let headerRoot ← liftRoot (SszType.hashTreeRoot header.beacon)
          ensure (headerRoot = finalizedRoot) (.finalizedNotOfState finalizedRoot headerRoot)
          -- A block of an earlier fork has its header made at that fork, then upgraded.
          --
          -- The upgrade keeps the beacon header, so the root checked before it stays the same.
          header.upgrade config fork finalizedEarlier
        else do
          -- A zero `r` names the genesis block, at the genesis slot; the header stays empty.
          --
          -- A block at another slot fails, with the root of its message.
          unless finalized.message.slot = GENESIS_SLOT do
            throw (.finalizedNotOfState finalizedRoot
              (← liftRoot (SszType.hashTreeRoot finalized.message)))
          pure empty
      -- The branch proves `r` in the attested state, at the index of the fork of its slot.
      let gindex ← finalizedRootGindexAtSlot (preset := preset) (fork := fork) config
        attestedState.slot
      pure (header, ← branchVector _ (← liftRoot (computeMerkleProof attestedState gindex)))
  -- The header of the attested block, and the sync aggregate and the slot of the block.
  return {
    attestedHeader := ← blockToLightClientHeader config attestedBlock
    nextSyncCommittee
    nextSyncCommitteeBranch
    finalizedHeader
    finalityBranch
    syncAggregate := aggregate
    signatureSlot := block.message.slot }

/-- Whether a full node considers an update: its attested and signature slots share a period. -/
def LightClientUpdate.isConsidered (update : LightClientUpdate preset fork) : Bool :=
  computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot ==
    computeSyncCommitteePeriodAtSlot preset update.signatureSlot

/-- An update of a light client, with its fork. -/
abbrev AnyLightClientUpdate (preset : Preset) : Type :=
  (fork : Fork) × LightClientUpdate preset fork

/-- Whether a new update ranks above an old one, each of its own fork.

The update of the earlier fork is upgraded to the later fork, for the comparison only. -/
def isBetterAnyUpdate (config : Config) (newUpdate oldUpdate : AnyLightClientUpdate preset) :
    Except LightClientError Bool :=
  -- A store of a later fork reads data of an earlier fork once upgraded.
  --
  -- The network keeps each update in its own form, so the upgrade serves the comparison only.
  if later : newUpdate.1 ≤ oldUpdate.1 then do
    return isBetterUpdate (← newUpdate.2.upgrade config oldUpdate.1 later) oldUpdate.2
  else do
    return isBetterUpdate newUpdate.2
      (← oldUpdate.2.upgrade config newUpdate.1 (Nat.le_of_lt (Nat.lt_of_not_le later)))

/-- The best updates of each sync committee period, after a full node reads one more update. -/
def recordBestUpdate (config : Config) (best : Std.TreeMap UInt64 (AnyLightClientUpdate preset))
    (update : AnyLightClientUpdate preset) :
    Except LightClientError (Std.TreeMap UInt64 (AnyLightClientUpdate preset)) := do
  -- An update counts only when its attested and signature slots share a period.
  if update.2.isConsidered then
    -- It belongs to the period of the slot of its attested header.
    let period := computeSyncCommitteePeriodAtSlot preset update.2.attestedHeader.beacon.slot
    -- It becomes the best of that period when the period has none, or when it ranks above it.
    --
    -- Of two updates that rank alike, the one read first stays.
    --
    -- The update kept is the one read, in its own fork, not its upgrade.
    match best[period]? with
    | none => return best.insert period update
    | some old =>
      if ← isBetterAnyUpdate config update old then return best.insert period update
      else return best
  else return best

/-- The best update of each sync committee period, among the updates that a full node derives. -/
def bestUpdatesByPeriod (config : Config) (candidates : List (AnyLightClientUpdate preset)) :
    Except LightClientError (Std.TreeMap UInt64 (AnyLightClientUpdate preset)) :=
  -- The caller gives only updates that a full node derives, with the minimum of signers.
  --
  -- The caller gives only the updates whose aggregate is from a block of the canonical chain.
  --
  -- The candidates may be of different forks, as in a period that spans a fork.
  --
  -- The candidates are read in order, from no update for any period.
  candidates.foldlM (recordBestUpdate config) ∅

/-- The finality update that an update gives: its headers, its finality branch and signature. -/
def createLightClientFinalityUpdate (update : LightClientUpdate preset fork) :
    LightClientFinalityUpdate preset fork where
  attestedHeader := update.attestedHeader
  finalizedHeader := update.finalizedHeader
  finalityBranch := update.finalityBranch
  syncAggregate := update.syncAggregate
  signatureSlot := update.signatureSlot

/-- The optimistic update that an update gives: its attested header and signature. -/
def createLightClientOptimisticUpdate (update : LightClientUpdate preset fork) :
    LightClientOptimisticUpdate preset fork where
  attestedHeader := update.attestedHeader
  syncAggregate := update.syncAggregate
  signatureSlot := update.signatureSlot

/-- Whether a new update is later than an old one.

The slot of the attested header decides; the signature slot breaks a tie. -/
def isLaterUpdate (newUpdate oldUpdate : AnyLightClientUpdate preset) : Bool :=
  let newAttested := newUpdate.2.attestedHeader.beacon.slot
  let oldAttested := oldUpdate.2.attestedHeader.beacon.slot
  decide (oldAttested < newAttested) ||
    (oldAttested == newAttested &&
      decide (oldUpdate.2.signatureSlot < newUpdate.2.signatureSlot))

/-- The update that both the latest finality and the latest optimistic update are derived from.

The source asks for the highest attested slot, and the highest signature slot of those.

The caller gives only the updates whose aggregate is from a block of the canonical chain.

The one read first stays when two updates are alike. -/
def latestUpdate (candidates : List (AnyLightClientUpdate preset)) :
    Option (AnyLightClientUpdate preset) :=
  match candidates with
  | [] => none
  | first :: rest =>
    some (rest.foldl (fun best u => if isLaterUpdate u best then u else best) first)

end EthLib.Consensus
