module

public import EthLib.Base.Hex
public import EthLib.Consensus.Accessors
public import EthLib.Consensus.Containers.Forked
public import EthLib.Consensus.Containers.State
public import EthLib.Consensus.Time
public import EthLib.Consensus.Transition.Basic
public import Std.Data.TreeMap

/-!
# `Consensus.ForkChoice.Store`

The store of the fork choice: what a node has seen of the chain, and the time.

The fork choice is LMD-GHOST from the justified checkpoint, as Gasper section 3 defines it.

The source is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).

The store starts from a trusted anchor: a block and the state after it.

It never rolls back before the anchor.

The store holds the blocks, states, votes and payloads of every fork, each with its fork.

Each rule takes the fork whose rules run.

The head, the boost, the reorg checks and the attestation handlers read states at their own fork.

So do the sources of balances of the fast confirmation rule.

Each reads the fields that every fork has.

The block handler and the consensus check of the Beacon API run from the state of the parent.

That state crosses the upgrades on the way, as the spec upgrades a state in its slot processing.

A vote of the payload committee reads the state after the block it names, at that state's fork.

The gossip checks and the attestation data still read their state at the rules fork.

So does the computation of the target state of an attestation.

So do the pulled-up head and the execution block hash of the fast confirmation rule.

A later step makes them cross the upgrade.

A node of the fork choice is a block root with a payload status.

Before Gloas every node is pending, so a node and a block are the same thing.

An ancestor walk follows the parent of each block back to a slot.

A parent at a slot no lower than its child cannot happen in a store that the handlers build.

The walk fails there, so that it always ends.

From Gloas a node also says whether the payload of its block is known.

The walk gives each parent the status of its payload as its child builds on it.

From Gloas the store also holds the payloads it has verified and the votes of the payload committee.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The status of the payload of a node: pending, then empty or full from Gloas. -/
inductive PayloadStatus where
  /-- The block is known without its payload. -/
  | empty
  /-- The block and its payload are known. -/
  | full
  /-- The node stands for the block, whatever its payload. -/
  | pending
  deriving DecidableEq, Repr, Inhabited

/-- The number of a payload status, which breaks a tie between two nodes of one block.

The Gloas fork choice specification sets the three numbers, §Constants. -/
def PayloadStatus.code : PayloadStatus → UInt8
  | .empty => 0
  | .full => 1
  | .pending => 2

/-- A node of the fork choice: a block root and the status of its payload. -/
structure ForkChoiceNode where
  /-- The root of the block. -/
  root : Root
  /-- The status of the payload of the block. -/
  payloadStatus : PayloadStatus := .pending
  deriving DecidableEq, Repr, Inhabited

/-- The order of nodes by root as bytes, then by the number of the payload status. -/
def ForkChoiceNode.compare (a b : ForkChoiceNode) : Ordering :=
  (Ord.compare a.root b.root).then (Ord.compare a.payloadStatus.code b.payloadStatus.code)

/-- The latest vote of a validator: when it votes and the root of the block it votes for.

Before Gloas the vote has its target epoch.

From Gloas it has its slot instead, and whether it votes for the payload of the block. -/
structure LatestMessage (fork : Fork) where
  /-- The target epoch of the vote, before Gloas. -/
  epoch : Until .glamsterdam fork Epoch
  /-- The slot of the vote, from Gloas. -/
  slot : Since .glamsterdam fork Slot
  /-- The root of the block of the vote. -/
  root : Root
  /-- Whether the vote says that the payload of the block is present, from Gloas. -/
  payloadPresent : Since .glamsterdam fork Bool

/-- The epoch of a vote: its target epoch before Gloas, the epoch of its slot from Gloas. -/
def getLatestMessageEpoch (preset : Preset) {fork : Fork} (message : LatestMessage fork) : Epoch :=
  -- From Gloas `floor(s / SLOTS_PER_EPOCH)` for the slot `s` of the vote.
  --
  -- Before Gloas its target epoch.
  if gloas : .glamsterdam ≤ fork then computeEpochAtSlot preset (message.slot gloas)
  else message.epoch (Nat.lt_of_not_le gloas)

/-- The number that orders the votes of one validator: its epoch before Gloas, its slot from Gloas.

Of two votes on one side of Gloas, a vote replaces an earlier one only when this number grows. -/
def LatestMessage.rank {fork : Fork} (message : LatestMessage fork) : UInt64 :=
  -- From Gloas the slot of the vote, before Gloas its target epoch.
  if gloas : .glamsterdam ≤ fork then message.slot gloas
  else message.epoch (Nat.lt_of_not_le gloas)

/-- The vote of an attestation.

Before Gloas it has the target epoch.

From Gloas it has the slot, and it votes for the payload when the committee index is 1. -/
def LatestMessage.ofAttestation {preset : Preset} {fork : Fork}
    (attestation : Attestation preset fork) : LatestMessage fork where
  epoch := fun _ => attestation.data.target.epoch
  slot := fun _ => attestation.data.slot
  root := attestation.data.beaconBlockRoot
  -- From Gloas the index of the data is the payload vote: 1 for present, as EIP-7732 specifies.
  payloadPresent := fun _ => attestation.data.index == 1

/-- A latest vote together with its fork. -/
abbrev ForkedLatestMessage : Type := Forked LatestMessage

namespace ForkedLatestMessage

variable (message : ForkedLatestMessage)

/-- The root of the block of the vote. -/
def root : Root := message.value.root

/-- The epoch of the vote, read at the fork of the vote. -/
def epoch (preset : Preset) : Epoch := getLatestMessageEpoch preset message.value

/-- The slot of the vote, which only a vote from Gloas has. -/
def slot? : Option Slot :=
  if gloas : .glamsterdam ≤ message.fork then some (message.value.slot gloas) else none

/-- Whether the vote says that the payload of its block is present; only a vote from Gloas can. -/
def payloadPresent : Bool :=
  -- From Gloas, the payload vote of the message.
  --
  -- Before Gloas a vote has no payload vote, so false.
  if gloas : .glamsterdam ≤ message.fork then message.value.payloadPresent gloas else false

/-- Whether a vote replaces an older vote of the same validator.

Two votes on one side of Gloas compare by rank: target epoch before, slot from Gloas.

Two votes on opposite sides of Gloas compare by epoch. -/
def replaces (preset : Preset) (new old : ForkedLatestMessage) : Bool :=
  -- On one side of Gloas the newer vote has the greater rank, as each fork specifies.
  if (.glamsterdam ≤ new.fork ↔ .glamsterdam ≤ old.fork) then old.value.rank < new.value.rank
  -- EthLib's choice: across Gloas the newer vote has the greater epoch.
  --
  -- The source compares target epochs before Gloas and slots from Gloas, so it leaves that open.
  --
  -- Every vote has an epoch, and a validated vote has the target epoch of its slot.
  --
  -- For such votes the epoch order never contradicts the order of each fork.
  --
  -- A tie keeps the older vote.
  else old.epoch preset < new.epoch preset

end ForkedLatestMessage

/-- The order of checkpoints by epoch, then by root, which keys the checkpoint states. -/
def Checkpoint.compare (a b : Checkpoint) : Ordering :=
  (Ord.compare a.epoch b.epoch).then (Ord.compare a.root b.root)

/-- An error of the fork choice. -/
inductive ForkChoiceError where
  /-- The anchor block does not commit to the anchor state.

  The error gives the state root of the block, then the root of the state. -/
  | anchorStateMismatch (blockStateRoot stateRoot : Root)
  /-- No block of the store has the root. -/
  | unknownBlock (root : Root)
  /-- The store holds no state for the checkpoint. -/
  | unknownCheckpointState (checkpoint : Checkpoint)
  /-- The store holds no state after the block with the root. -/
  | unknownBlockState (root : Root)
  /-- The store holds no unrealized justified checkpoint for the block with the root. -/
  | unknownUnrealizedJustification (root : Root)
  /-- A block of the store has a parent at a slot no lower than its own. -/
  | parentSlotNotLower (root : Root)
  /-- A time or a slot leaves the 64-bit range. -/
  | arith (error : ArithError)
  /-- A root cannot be computed. -/
  | ssz (error : Err)
  /-- A state accessor fails. -/
  | accessor (error : AccessorError)
  /-- The state transition rejects a block, or a state or an attestation cannot be checked. -/
  | transition (error : TransitionError)
  /-- The store holds no timeliness for the block with the root. -/
  | unknownBlockTimeliness (root : Root)
  /-- A block is from a slot after the current one.

  The error gives the slot of the block, then the current slot. -/
  | futureBlock (slot currentSlot : Slot)
  /-- A block is not after the first slot of the finalized epoch.

  The error gives the slot of the block, then that first slot. -/
  | blockNotAfterFinalized (slot finalizedSlot : Slot)
  /-- The chain of a block does not hold the finalized block. -/
  | notDescendantOfFinalized (root : Root)
  /-- The target of an attestation is neither in the current epoch nor in the previous one.

  The error gives the target epoch, then the current epoch. -/
  | targetEpochNotRecent (epoch currentEpoch : Epoch)
  /-- The target epoch of an attestation is not the epoch of its slot.

  The error gives the target epoch, then the epoch of the slot. -/
  | targetEpochMismatch (epoch slotEpoch : Epoch)
  /-- An attestation votes for a block from a slot after its own.

  The error gives the root of the block, the slot of the attestation and the slot of the block. -/
  | futureVote (root : Root) (attestationSlot blockSlot : Slot)
  /-- The target of an attestation is not the checkpoint block of the chain of its vote.

  The error gives the target root, then the root of that checkpoint block. -/
  | targetNotCheckpointBlock (root checkpointRoot : Root)
  /-- An attestation is from the current slot or a later one.

  The error gives the slot of the attestation, then the current slot. -/
  | attestationNotYetDue (slot currentSlot : Slot)
  /-- An indexed attestation is not valid in the state that checks it.

  The error gives the data of the attestation. -/
  | invalidIndexedAttestation (data : AttestationData)
  /-- The two attestations of an attester slashing are not slashable together.

  The error gives the data of the first attestation, then that of the second. -/
  | notSlashable (data1 data2 : AttestationData)
  /-- The proposer asks for its head while that head still holds the boost. -/
  | boostNotWornOff (root : Root)
  /-- A tick does not move the clock to a later slot. -/
  | tickNotAdvancing (slot : Slot)
  /-- The rule of this fork is not yet specified here. -/
  | forkNotYetSpecified (fork : Fork)
  /-- The node does not know the proof-of-work block of the hash. -/
  | unknownPowBlock (hash : Hash32)
  /-- The proof-of-work block of the hash is not terminal. -/
  | notTerminalPowBlock (hash : Hash32)
  /-- A block uses the configured terminal block hash before the epoch that activates it.

  The error gives the epoch of the block, then the activation epoch. -/
  | terminalBlockHashNotActive (epoch activationEpoch : Epoch)
  /-- The payload of a block does not follow the configured terminal block hash. -/
  | notTerminalBlockHash (hash : Hash32)
  /-- The node does not hold the blobs of the block with the root. -/
  | blobsUnavailable (root : Root)
  /-- A blob, a commitment or a proof is not a valid input of KZG. -/
  | kzg (error : Cryptography.Kzg.KzgError)
  /-- The proofs do not show that the blobs of the block with the root match its commitments. -/
  | blobsNotMatching (root : Root)
  /-- The node cannot get every column that it samples for the block with the root. -/
  | columnsUnavailable (root : Root)
  /-- A column of the block with the root has a wrong shape, or its proofs do not match. -/
  | invalidColumns (root : Root)
  /-- The store holds no votes of the payload committee for the block with the root. -/
  | unknownPayloadVotes (root : Root)
  /-- A choice between the full and the empty node is asked of the pending node of a block. -/
  | pendingNode (root : Root)
  /-- The block with the root is not from the slot before the current one.

  The error gives the root, the slot of the block and the current slot. -/
  | notPreviousSlot (root : Root) (blockSlot currentSlot : Slot)
  /-- From Gloas the index of an attestation, its vote on the payload, is neither 0 nor 1. -/
  | invalidAttestationIndex (index : UInt64)
  /-- An attestation from the slot of the block with the root says that the payload is present. -/
  | sameSlotPayloadVote (root : Root)
  /-- A vote or a block builds on the payload of the block with the root before it is verified. -/
  | payloadNotVerified (root : Root)
  /-- The validator is not in the payload committee of the slot that it votes for. -/
  | notInPtc (index : ValidatorIndex)
  /-- A vote of the payload committee from the wire is not for the current slot.

  The error gives the slot of the vote, then the current slot. -/
  | ptcVoteNotCurrent (slot currentSlot : Slot)
  /-- The signature of a vote of the payload committee does not verify.

  The error gives the index of the voter and the slot of the vote. -/
  | invalidPayloadAttestation (validatorIndex : ValidatorIndex) (slot : Slot)
  /-- The discount of the block with the root exceeds the committee weight since its parent. -/
  | supportDiscountAboveMaximum (root : Root)
  /-- From PQ, a block and the target of one of its attestations differ in shuffling.

  The error gives the dependent root of the block, then that of the target. -/
  | shufflingMismatch (blockDependentRoot targetDependentRoot : Root)
  /-- A vote of the payload committee names a position past the votes of its block in the store.

  The error gives the root of the block, then the position. -/
  | ptcPositionOutOfRange (root : Root) (position : Nat)
  /-- The block with the root is of another fork than the rule that reads it.

  The error gives the root of the block, then its fork. -/
  | blockOfOtherFork (root : Root) (fork : Fork)
  /-- The state after the block with the root is of another fork than the rule that reads it.

  The error gives the root of the block, then the fork of the state. -/
  | blockStateOfOtherFork (root : Root) (fork : Fork)
  /-- From Fulu to PQ, a block from `ATTESTER_SLASHINGS_DISABLED_EPOCH` has an attester slashing.

  The error gives the root of the block. -/
  | attesterSlashingsDisabled (root : Root)
  deriving Repr

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning.

The codes 43 to 52 and 58 to 60 are retired, and no constructor takes them again. -/
def ForkChoiceError.code : ForkChoiceError → UInt32
  | .anchorStateMismatch .. => 1
  | .unknownBlock _ => 2
  | .unknownCheckpointState _ => 3
  | .unknownBlockState _ => 4
  | .unknownUnrealizedJustification _ => 5
  | .parentSlotNotLower _ => 6
  | .arith _ => 7
  | .ssz _ => 8
  | .accessor _ => 9
  | .transition _ => 10
  | .unknownBlockTimeliness _ => 11
  | .futureBlock .. => 12
  | .blockNotAfterFinalized .. => 13
  | .notDescendantOfFinalized _ => 14
  | .targetEpochNotRecent .. => 15
  | .targetEpochMismatch .. => 16
  | .futureVote .. => 17
  | .targetNotCheckpointBlock .. => 18
  | .attestationNotYetDue .. => 19
  | .invalidIndexedAttestation _ => 20
  | .notSlashable .. => 21
  | .boostNotWornOff _ => 22
  | .tickNotAdvancing _ => 23
  | .forkNotYetSpecified _ => 24
  | .unknownPowBlock _ => 25
  | .notTerminalPowBlock _ => 26
  | .terminalBlockHashNotActive .. => 27
  | .notTerminalBlockHash _ => 28
  | .blobsUnavailable _ => 29
  | .kzg _ => 30
  | .blobsNotMatching _ => 31
  | .columnsUnavailable _ => 32
  | .invalidColumns _ => 33
  | .unknownPayloadVotes _ => 34
  | .pendingNode _ => 35
  | .notPreviousSlot .. => 36
  | .invalidAttestationIndex _ => 37
  | .sameSlotPayloadVote _ => 38
  | .payloadNotVerified _ => 39
  | .notInPtc _ => 40
  | .ptcVoteNotCurrent .. => 41
  | .invalidPayloadAttestation .. => 42
  | .supportDiscountAboveMaximum _ => 53
  | .shufflingMismatch .. => 54
  | .ptcPositionOutOfRange .. => 55
  | .blockOfOtherFork .. => 56
  | .blockStateOfOtherFork .. => 57
  | .attesterSlashingsDisabled _ => 61

/-- A root or a hash in hex, for the message of an error. -/
def ForkChoiceError.hex {n : Nat} (bytes : Vector UInt8 n) : String :=
  hexString bytes.toList

/-- The slot, the block root and the target of attestation data, for the message of an error. -/
def ForkChoiceError.describeData (data : AttestationData) : String :=
  s!"slot {data.slot}, block {hex data.beaconBlockRoot}, source epoch {data.source.epoch}, " ++
    s!"target epoch {data.target.epoch}"

open ForkChoiceError in
/-- The message of an error, with the values that its check compared. -/
instance : ToString ForkChoiceError where
  toString
    | .anchorStateMismatch blockStateRoot stateRoot =>
      s!"expected the anchor state root {hex stateRoot}, got the block's state root " ++
        hex blockStateRoot
    | .unknownBlock root => s!"no known block has root {hex root}"
    | .unknownCheckpointState checkpoint =>
      s!"no state for the checkpoint at epoch {checkpoint.epoch}, root {hex checkpoint.root}"
    | .unknownBlockState root => s!"no state after the block {hex root}"
    | .unknownUnrealizedJustification root =>
      s!"no unrealized justified checkpoint for the block {hex root}"
    | .parentSlotNotLower root => s!"the block {hex root} has a parent at no lower slot"
    | .arith error => s!"arithmetic: {reprStr error}"
    | .ssz error => s!"a root cannot be computed: {reprStr error}"
    | .accessor error => s!"a state accessor fails: {reprStr error}"
    | .transition error => s!"the state transition fails: {error}"
    | .unknownBlockTimeliness root => s!"no timeliness for the block {hex root}"
    | .futureBlock slot currentSlot => s!"block slot {slot} is after the current slot {currentSlot}"
    | .blockNotAfterFinalized slot finalizedSlot =>
      s!"block slot {slot} is not after the start slot {finalizedSlot} of the finalized epoch"
    | .notDescendantOfFinalized root =>
      s!"the block {hex root} does not descend from the finalized block"
    | .targetEpochNotRecent epoch currentEpoch =>
      s!"target epoch {epoch} is neither the current epoch {currentEpoch} nor the one before"
    | .targetEpochMismatch epoch slotEpoch =>
      s!"target epoch {epoch}, expected the epoch of the slot {slotEpoch}"
    | .futureVote root attestationSlot blockSlot =>
      s!"the attestation at slot {attestationSlot} votes for the block {hex root} " ++
        s!"at the later slot {blockSlot}"
    | .targetNotCheckpointBlock root checkpointRoot =>
      s!"expected target root {hex checkpointRoot}, got {hex root}"
    | .attestationNotYetDue slot currentSlot =>
      s!"the attestation at slot {slot} is not before the current slot {currentSlot}"
    | .invalidIndexedAttestation data =>
      s!"the indexed attestation is not valid: {describeData data}"
    | .notSlashable data1 data2 =>
      s!"the attestations are not slashable together: {describeData data1}; {describeData data2}"
    | .boostNotWornOff root => s!"the head {hex root} still holds the proposer boost"
    | .tickNotAdvancing slot => s!"a tick at slot {slot} does not advance the clock"
    | .forkNotYetSpecified fork => s!"the fork choice of {fork.name} is not specified"
    | .unknownPowBlock hash => s!"no known proof-of-work block has hash {hex hash}"
    | .notTerminalPowBlock hash => s!"the proof-of-work block {hex hash} is not terminal"
    | .terminalBlockHashNotActive epoch activationEpoch =>
      s!"epoch {epoch} is before the terminal block hash activation epoch {activationEpoch}"
    | .notTerminalBlockHash hash => s!"parent hash {hex hash} is not the terminal block hash"
    | .blobsUnavailable root => s!"the blobs of the block {hex root} are not available"
    | .kzg error => s!"KZG: {reprStr error}"
    | .blobsNotMatching root => s!"the blobs of the block {hex root} do not match its commitments"
    | .columnsUnavailable root => s!"the sampled columns of the block {hex root} are not available"
    | .invalidColumns root => s!"a column of the block {hex root} is not valid"
    | .unknownPayloadVotes root => s!"no payload committee votes for the block {hex root}"
    | .pendingNode root => s!"the node of the block {hex root} is pending"
    | .notPreviousSlot root blockSlot currentSlot =>
      s!"the block {hex root} at slot {blockSlot} is not from the slot before " ++
        s!"the current slot {currentSlot}"
    | .invalidAttestationIndex index => s!"attestation index {index} is neither 0 nor 1"
    | .sameSlotPayloadVote root =>
      s!"an attestation in the slot of the block {hex root} votes for its payload"
    | .payloadNotVerified root => s!"the payload of the block {hex root} is not verified"
    | .notInPtc index => s!"validator {index} is not in the payload committee"
    | .ptcVoteNotCurrent slot currentSlot =>
      s!"payload committee vote at slot {slot}, expected the current slot {currentSlot}"
    | .invalidPayloadAttestation index slot =>
      s!"the payload committee vote of validator {index} at slot {slot} has an invalid signature"
    | .supportDiscountAboveMaximum root =>
      s!"the support discount of the block {hex root} exceeds the committee weight since its parent"
    | .shufflingMismatch blockDependentRoot targetDependentRoot =>
      s!"the block has the shuffling dependent root {hex blockDependentRoot}, " ++
        s!"its attestation's target {hex targetDependentRoot}"
    | .ptcPositionOutOfRange root position =>
      s!"no payload committee vote at position {position} for the block {hex root}"
    | .blockOfOtherFork root fork => s!"the block {hex root} is of the other fork {fork.name}"
    | .blockStateOfOtherFork root fork =>
      s!"the state after the block {hex root} is of the other fork {fork.name}"
    | .attesterSlashingsDisabled root =>
      s!"the block {hex root} carries attester slashings, which are disabled from its epoch"

variable (preset : Preset) (fork : Fork)

/-- The store of the fork choice.

The blocks, states, votes and payloads carry their own forks.

A rule takes the fork whose rules run. -/
structure Store (preset : Preset) where
  /-- The time, in milliseconds since the Unix epoch. -/
  timeMs : UInt64
  /-- The time of genesis, in milliseconds since the Unix epoch. -/
  genesisTimeMs : UInt64
  /-- The justified checkpoint, from which LMD-GHOST starts. -/
  justifiedCheckpoint : Checkpoint
  /-- The finalized checkpoint, with which every viable block agrees. -/
  finalizedCheckpoint : Checkpoint
  /-- The greatest justified checkpoint, counting votes that no epoch has processed yet. -/
  unrealizedJustifiedCheckpoint : Checkpoint
  /-- The greatest finalized checkpoint, counting votes that no epoch has processed yet. -/
  unrealizedFinalizedCheckpoint : Checkpoint
  /-- The root of the timely block of the current slot, or zero. -/
  proposerBoostRoot : Root
  /-- The validators known to have voted for two blocks at one target. -/
  equivocatingIndices : List ValidatorIndex
  /-- The known blocks, each with its fork, by root. -/
  blocks : Std.TreeMap Root (ForkedBeaconBlock preset)
  /-- The state after each known block, with its fork, by root. -/
  blockStates : Std.TreeMap Root (ForkedBeaconState preset)
  /-- Whether each block arrived in its slot before the attestation deadline. -/
  blockTimeliness : Std.TreeMap Root Bool
  /-- Whether each block arrived in its slot before the deadline of the payload committee.

  In a store that the handlers build, it is empty before Gloas. -/
  ptcTimeliness : Std.TreeMap Root Bool
  /-- The state at each checkpoint, with its fork and the checkpoint's epoch processed. -/
  checkpointStates : Std.TreeMap Checkpoint (ForkedBeaconState preset) Checkpoint.compare
  /-- The latest vote of each validator, with its fork. -/
  latestMessages : Std.TreeMap ValidatorIndex ForkedLatestMessage
  /-- The unrealized justified checkpoint of each block. -/
  unrealizedJustifications : Std.TreeMap Root Checkpoint
  /-- The verified payload of each block whose payload has arrived, with its fork.

  In a store that the handlers build, it is empty before Gloas. -/
  payloads : Std.TreeMap Root (ForkedExecutionPayloadEnvelope preset)
  /-- The vote of each member of the payload committee on whether the payload came on time.

  In a store that the handlers build, it is empty before Gloas.

  From Gloas, in such a store, each block has one entry per position of the committee. -/
  payloadTimelinessVote : Std.TreeMap Root (Array (Option Bool))
  /-- The vote of each member of the payload committee on whether the blob data is available.

  In a store that the handlers build, it is empty before Gloas.

  From Gloas, in such a store, each block has one entry per position of the committee. -/
  payloadDataAvailabilityVote : Std.TreeMap Root (Array (Option Bool))

variable {preset fork}

/-- The store that starts from an anchor block and the state after it.

From Gloas the anchor has no payload and no committee vote yet.
-/
def getForkchoiceStore (config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) : Except ForkChoiceError (Store preset) := do
  -- The state root of the anchor block must be the root of the anchor state.
  let stateRoot ← (SszType.hashTreeRoot anchorState).mapError .ssz
  if anchorBlock.stateRoot ≠ stateRoot then
    throw (.anchorStateMismatch anchorBlock.stateRoot stateRoot)
  -- The anchor is justified and finalized at the epoch `e` of its state: the checkpoint `(e, r)`.
  --
  -- Here `r` is the root of the anchor block.
  let anchorRoot ← (SszType.hashTreeRoot anchorBlock).mapError .ssz
  let anchorEpoch := getCurrentEpoch anchorState
  let checkpoint : Checkpoint := { epoch := anchorEpoch, root := anchorRoot }
  -- The time of the store is the start of the slot of the anchor state, in milliseconds.
  let genesisTimeMs := secondsToMilliseconds anchorState.genesisTime
  let timeMs ← (computeTimeAtSlotMs config genesisTimeMs anchorState.slot).mapError .arith
  -- From Gloas the anchor is timely for the deadline of the payload committee.
  --
  -- Before Gloas the maps of the payload committee are empty.
  let ptcTimeliness : Std.TreeMap Root Bool :=
    if .glamsterdam ≤ fork then Std.TreeMap.empty.insert anchorRoot true else ∅
  -- From Gloas the anchor has no committee vote yet: one empty entry per position.
  let noVotes : Std.TreeMap Root (Array (Option Bool)) :=
    if .glamsterdam ≤ fork then
      Std.TreeMap.empty.insert anchorRoot (Array.replicate (ptcSize preset fork).toNat none)
    else ∅
  return {
    timeMs, genesisTimeMs
    justifiedCheckpoint := checkpoint
    finalizedCheckpoint := checkpoint
    unrealizedJustifiedCheckpoint := checkpoint
    unrealizedFinalizedCheckpoint := checkpoint
    proposerBoostRoot := Vector.replicate 32 0
    equivocatingIndices := []
    blocks := Std.TreeMap.empty.insert anchorRoot ⟨fork, anchorBlock⟩
    blockStates := Std.TreeMap.empty.insert anchorRoot ⟨fork, anchorState⟩
    -- From Gloas the anchor is timely for the attestation deadline.
    blockTimeliness := if .glamsterdam ≤ fork then Std.TreeMap.empty.insert anchorRoot true else ∅
    ptcTimeliness
    checkpointStates := Std.TreeMap.empty.insert checkpoint ⟨fork, anchorState⟩
    latestMessages := ∅
    unrealizedJustifications := Std.TreeMap.empty.insert anchorRoot checkpoint
    payloads := ∅
    payloadTimelinessVote := noVotes
    payloadDataAvailabilityVote := noVotes }

namespace Store

variable (config : Config) (store : Store preset)

/-- The current slot: the slot at the time of the store. -/
def getCurrentSlot : Except ForkChoiceError Slot :=
  -- `floor((t - g) / SLOT_DURATION_MS)`, for the time `t` and the genesis time `g`.
  (computeSlotAtTimeMs config store.genesisTimeMs store.timeMs).mapError .arith

/-- The epoch of the current slot. -/
def getCurrentStoreEpoch : Except ForkChoiceError Epoch :=
  -- `floor(s / SLOTS_PER_EPOCH)`, for the current slot `s`.
  return computeEpochAtSlot preset (← store.getCurrentSlot config)

/-- The time since the start of the current slot, in milliseconds. -/
def getTimeIntoSlotMs : Except ForkChoiceError UInt64 := do
  -- The time of the store less the start of the current slot.
  let start ← (computeTimeAtSlotMs config store.genesisTimeMs
    (← store.getCurrentSlot config)).mapError .arith
  return store.timeMs - start

/-- The block of a root, or an error when the store holds none. -/
def block (root : Root) : Except ForkChoiceError (ForkedBeaconBlock preset) :=
  match store.blocks[root]? with
  | some block => return block
  | none => throw (.unknownBlock root)

/-- The block of a root at the fork of a rule, or an error for none or another fork. -/
def blockAt (fork : Fork) (root : Root) : Except ForkChoiceError (BeaconBlock preset fork) := do
  let block ← store.block root
  -- The block, when it is of the fork of the rule.
  --
  -- A block of another fork is an error.
  match block.get? fork with
  | some value => return value
  | none => throw (.blockOfOtherFork root block.fork)

/-- The state of a checkpoint, with its fork, or an error when the store holds none.

A rule reads it at its own fork, for the fields that every fork has. -/
def checkpointState (checkpoint : Checkpoint) : Except ForkChoiceError (ForkedBeaconState preset) :=
  match store.checkpointStates[checkpoint]? with
  | some forked => return forked
  | none => throw (.unknownCheckpointState checkpoint)

/-- The state after a block, with its fork, or an error when the store holds none.

A rule reads it at its own fork, for the fields that every fork has. -/
def forkedBlockState (root : Root) : Except ForkChoiceError (ForkedBeaconState preset) :=
  match store.blockStates[root]? with
  | some forked => return forked
  | none => throw (.unknownBlockState root)

/-- The state after a block at the fork of a rule, or an error for none or another fork. -/
def blockState (fork : Fork) (root : Root) : Except ForkChoiceError (BeaconState preset fork) :=
  match store.blockStates[root]? with
  | some forked =>
    -- The state, when it is of the fork of the rule.
    --
    -- A state of another fork is an error.
    match forked.get? fork with
    | some state => return state
    | none => throw (.blockStateOfOtherFork root forked.fork)
  | none => throw (.unknownBlockState root)

/-- The state after the block with a root, when the store holds it at the fork of a rule. -/
def blockState? (fork : Fork) (root : Root) : Option (BeaconState preset fork) :=
  -- EthLib's choice: a state of another fork reads as none, as if the store held no state.
  (store.blockState fork root).toOption

/-- The verified payload of a block, with its fork, or an error when there is none.

A rule reads the payload at its own fork. -/
def payload (root : Root) :
    Except ForkChoiceError (ForkedExecutionPayloadEnvelope preset) :=
  match store.payloads[root]? with
  | some envelope => return envelope
  | none => throw (.payloadNotVerified root)

/-- Whether the store holds the verified payload of the block with a root. -/
def isPayloadVerified (root : Root) : Bool :=
  -- The root is a key of the verified payloads.
  --
  -- EthLib's choice: this presence check counts a payload of any fork, as the source's check does.
  store.payloads.contains root

/-- The status of the payload of a parent that a child builds on, under the rules of a fork. -/
def parentPayloadStatus (fork : Fork) (block parent : ForkedBeaconBlock preset) : PayloadStatus :=
  if .glamsterdam ≤ fork then
    match block.bidParentBlockHash with
    -- The parent is full when the child's bid builds on the block hash of its bid.
    --
    -- EthLib's choice: a parent without a bid, before Gloas, is empty.
    --
    -- The source reads the bid of the parent unguarded, so it leaves that case open.
    | some parentBlockHash => if some parentBlockHash = parent.bidBlockHash then .full else .empty
    -- EthLib's choice: a child without a bid, before Gloas, builds on an empty parent.
    | none => .empty
  -- Before Gloas a block has no separate payload, so the parent is pending.
  else .pending

/-- The status of the payload of the parent of a block, which the store must hold. -/
def getParentPayloadStatus (fork : Fork) (block : ForkedBeaconBlock preset) :
    Except ForkChoiceError PayloadStatus :=
  -- The parent is the block of the parent root, which the store must hold.
  return parentPayloadStatus fork block (← store.block block.parentRoot)

/-- Whether a block builds on the full parent: its parent with its payload. -/
def isParentNodeFull (fork : Fork) (block : ForkedBeaconBlock preset) :
    Except ForkChoiceError Bool :=
  -- The status of the parent is full.
  return (← store.getParentPayloadStatus fork block) == .full

/-- The ancestor of a node at a slot: the node itself, or its latest ancestor at or below the slot.

Before Gloas every node of the walk is pending. -/
def getAncestor (fork : Fork) (node : ForkChoiceNode) (slot : Slot) :
    Except ForkChoiceError ForkChoiceNode :=
  match _found : store.blocks[node.root]? with
  | none => throw (.unknownBlock node.root)
  | some block =>
    -- A block at or below the slot is the ancestor.
    if block.slot ≤ slot then pure node
    else
      match _parentFound : store.blocks[block.parentRoot]? with
      | none => throw (.unknownBlock block.parentRoot)
      | some parent =>
        -- Else the walk goes to the parent, with the payload status that the block builds on.
        --
        -- A parent at a slot no lower than its block fails, so that the walk ends.
        if _lower : parent.slot < block.slot then
          getAncestor fork ⟨block.parentRoot, parentPayloadStatus fork block parent⟩ slot
        else throw (.parentSlotNotLower node.root)
termination_by (store.blocks[node.root]?.map (·.slot.toNat)).getD 0
decreasing_by
  simp only [_found, _parentFound, Option.map_some, Option.getD_some]
  exact UInt64.lt_iff_toNat_lt.mp _lower

/-- Whether a node descends from another: its ancestor at the other's slot is that node.

A pending ancestor stands for its block, so both of its payload statuses descend from it. -/
def isAncestor (fork : Fork) (node ancestor : ForkChoiceNode) : Except ForkChoiceError Bool := do
  -- The ancestor of the node at the slot of the other.
  let ancestorBlock ← store.block ancestor.root
  let found ← store.getAncestor fork node ancestorBlock.slot
  -- From Gloas it has the same root, and the same payload status or a pending one.
  if .glamsterdam ≤ fork then
    return found.root == ancestor.root &&
      (found.payloadStatus == ancestor.payloadStatus || ancestor.payloadStatus == .pending)
  -- Before Gloas it is the other node.
  else return found == ancestor

/-- The checkpoint block of an epoch in the chain of a block: its ancestor at the epoch's start. -/
def getCheckpointBlock (fork : Fork) (root : Root) (epoch : Epoch) :
    Except ForkChoiceError Root := do
  -- For the epoch `e`, the root of the ancestor of the pending node at `e * SLOTS_PER_EPOCH`.
  let start ← (computeStartSlotAtEpoch preset epoch).mapError .arith
  return (← store.getAncestor fork { root } start).root

end Store

end EthLib.Consensus
