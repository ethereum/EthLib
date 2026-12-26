module

public import EthLib.Consensus.Containers.PowBlock
public import EthLib.Consensus.DataAvailability.Column
public import EthLib.Consensus.ForkChoice.Head
public import EthLib.Consensus.Transition.EpochJustification
public import EthLib.Consensus.Transition.ForkBoundary

/-!
# `Consensus.ForkChoice.Handlers`

The handlers of the fork choice: a tick of the clock, a block, an attestation and a slashing.

Each handler returns the new store, or an error that leaves the store as it was.

A tick moves the clock one slot at a time.

A new slot drops the proposer boost, and a new epoch realizes the checkpoints seen so far.

A block must extend the finalized block and pass the state transition.

It boosts its chain when it arrives on time, first in its slot, with the head's proposer shuffling.

Each block pulls its justification up to the end of its epoch, as if that epoch were processed.

An attestation updates the latest vote of each of its validators, if the vote is newer.

An attester slashing marks the validators in both of its attestations as equivocators.

A node also runs the attestations and the attester slashings of a block through their handlers.

The execution layer judges the payload of a block, and an argument stands for it.

At Bellatrix the first payload must follow a terminal block of proof of work, as EIP-3675 defines.

At Deneb and Electra the node must hold the blobs of a block, and they must match its commitments.

From Fulu the node must get the columns of data that it samples, and each must be valid.

From Gloas an attestation also votes on the payload of its block, through its index.

From Gloas a member of the payload committee votes on whether a payload came on time.

It also votes on whether the blob data of the payload is available.

Its vote counts for the block of its slot, from the wire or from a later block.

From Gloas the payload of a block comes later, in an envelope, with the data of its blobs.

The node checks that data and the envelope against the state after the block, then keeps it.

A block that builds on the payload of its parent needs that payload kept first.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Kzg

variable {preset : Preset} {fork : Fork}

/-- What a node asks outside the beacon chain to judge a block. -/
structure BlockSources (preset : Preset) (fork : Fork) where
  /-- The execution layer, which judges the payload. -/
  engine : ExecutionEngine preset fork
  /-- The proof-of-work block of a hash, if the node knows it. -/
  powBlock : Hash32 → Option PowBlock
  /-- The blobs of the block with a root and their proofs, if the node holds them all. -/
  blobsAndProofs : Root → Option (Array Blob × Array KZGProof)
  /-- The columns that the node gets for the block with a root, or none if it cannot get them. -/
  columns : Root → Option (Array (DataColumnSidecar preset fork))
  /-- The indices of the columns that the node samples for the block with a root.

  From Fulu a node should sample the columns of at least `SAMPLES_PER_SLOT` custody groups.

  They should include the columns of the groups that it custodies.

  EthLib does not check that this list is the sampling columns of the node. -/
  sampled : Root → List DataAvailability.ColumnIndex
  /-- The trusted setup of KZG, with which the node checks the blobs and the columns. -/
  setup : TrustedSetup

/-- Whether a proof-of-work block is terminal, by the definition of [EIP-3675].

[EIP-3675]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3675.md#definitions
-/
def isValidTerminalPowBlock (config : Config) (block parent : PowBlock) : Bool :=
  -- Its total difficulty is at least `TERMINAL_TOTAL_DIFFICULTY`, and that of its parent below it.
  decide (config.TERMINAL_TOTAL_DIFFICULTY ≤ block.totalDifficulty) &&
    decide (parent.totalDifficulty < config.TERMINAL_TOTAL_DIFFICULTY)

/-- Check that the first payload of the chain follows a terminal block of proof of work. -/
def validateMergeBlock (config : Config) (powBlock : Hash32 → Option PowBlock)
    (block : BeaconBlock preset fork) (bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam) :
    Except ForkChoiceError Unit := do
  let parentHash := (block.body.executionPayload bellatrix).parentHash
  -- A configured terminal block hash replaces the test, from its activation epoch on.
  --
  -- The epoch of the block is then at least the activation epoch, and the parent hash is that hash.
  if config.TERMINAL_BLOCK_HASH ≠ Vector.replicate 32 0 then
    let epoch := computeEpochAtSlot preset block.slot
    if epoch < config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH then
      throw (.terminalBlockHashNotActive epoch config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH)
    if parentHash ≠ config.TERMINAL_BLOCK_HASH then throw (.notTerminalBlockHash parentHash)
    return
  -- Otherwise the block of the parent hash is known.
  let some terminal := powBlock parentHash | throw (.unknownPowBlock parentHash)
  -- Not in EIP-3675: a block whose parent hash is zero is the genesis of its chain, with no parent.
  --
  -- It is terminal when it reaches the terminal total difficulty.
  if terminal.parentHash = ZERO_HASH then
    unless decide (config.TERMINAL_TOTAL_DIFFICULTY ≤ terminal.totalDifficulty) do
      throw (.notTerminalPowBlock parentHash)
    return
  -- Any other block has its own parent known.
  let some parent := powBlock terminal.parentHash | throw (.unknownPowBlock terminal.parentHash)
  -- The block is terminal with that parent.
  unless isValidTerminalPowBlock config terminal parent do throw (.notTerminalPowBlock parentHash)

/-- From Fulu: whether each of some columns of a block is valid.

From Gloas the commitments are those of the bid of the block, and before they are in each column.
-/
def columnsValid (config : Config) (setup : TrustedSetup) (root : Root)
    (sidecars : Array (DataColumnSidecar preset fork))
    (bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)) : Bool :=
  -- Each column belongs to the block, has a valid shape, and its proofs match the commitments.
  sidecars.all fun sidecar =>
    isDataColumnSidecarOfBlock preset sidecar root &&
      verifyDataColumnSidecar preset config sidecar bidCommitments &&
      verifyDataColumnSidecarKzgProofs setup sidecar bidCommitments

/-- From Fulu: whether the source returns every column of a block that the node samples, each valid.

The node passes the columns that it samples and the commitments of the blobs of the block.

A block with no blob has no column to sample, but the source must still answer for it. -/
def sampledColumnsAvailable (config : Config) (sources : BlockSources preset fork) (root : Root)
    (commitments : BlobKZGCommitments preset fork) (sampled : List DataAvailability.ColumnIndex) :
    Except ForkChoiceError Bool := do
  -- The source returns columns for the block.
  let some sidecars := sources.columns root | throw (.columnsUnavailable root)
  -- Unless the block has no blob, each sampled column is among the columns of the source.
  --
  -- A sampled column that the source does not return is unavailable, as when it cannot answer.
  unless commitments.data.isEmpty || sampled.all fun column => sidecars.any (·.index == column) do
    throw (.columnsUnavailable root)
  -- Each returned column at a sampled index is valid, against the commitments from Gloas.
  --
  -- The specification checks only the columns to sample, so a column outside the list is not read.
  pure (columnsValid config sources.setup root
    (sidecars.filter fun sidecar => sampled.contains sidecar.index) fun _ => commitments)

/-- At Fulu: whether a node gets every column of a block that it samples, each valid.

The root is that of the block, whose body gives the commitments. -/
def isSampledDataAvailable (config : Config) (sources : BlockSources preset fork)
    (block : BeaconBlock preset fork) (root : Root) (sampled : List DataAvailability.ColumnIndex)
    (range : .fusaka ≤ fork ∧ fork < .glamsterdam) : Except ForkChoiceError Bool :=
  -- The commitments of the body, which each column also carries before Gloas.
  sampledColumnsAvailable config sources root
    (block.body.blobKzgCommitments ⟨Nat.le_trans (by decide) range.1, range.2⟩) sampled

/-- From Gloas: whether a node gets every column of the payload of a block that it samples.

The root is that of the block, and the bid is the bid of that block, which gives the commitments.
-/
def isSampledPayloadDataAvailable (config : Config) (sources : BlockSources preset fork)
    (root : Root) (bid : ExecutionPayloadBid preset fork)
    (sampled : List DataAvailability.ColumnIndex) : Except ForkChoiceError Bool :=
  -- The commitments of the bid, against which each column is checked.
  sampledColumnsAvailable config sources root bid.blobKzgCommitments sampled

/-- From Deneb: whether the data of a block is available, as the node must check.

At Deneb and Electra the node must hold the blobs of the block and a proof for each.

Each proof must show that its blob matches the commitment at its position, as [EIP-4844] asks.

From Fulu the node must get every column that it samples, as [EIP-7594] asks.

The sources give the indices of the columns that the node samples, and the columns that it gets.

At Fulu a column must carry the header of the block, and a branch from its commitments to the body.

Each column must have a valid shape, and the proofs of its cells must match its commitments.

[EIP-4844]: https://eips.ethereum.org/EIPS/eip-4844#consensus-layer-validation
[EIP-7594]: https://eips.ethereum.org/EIPS/eip-7594#specification -/
def isDataAvailable (config : Config) (sources : BlockSources preset fork)
    (block : BeaconBlock preset fork) (root : Root)
    (range : .dencun ≤ fork ∧ fork < .glamsterdam) : Except ForkChoiceError Bool := do
  -- From Fulu, every column that the node samples, each valid, as EIP-7594 specifies.
  --
  -- Before Gloas a column carries its commitments, and the body of the block gives them too.
  if fulu : .fusaka ≤ fork then
    isSampledDataAvailable config sources block root (sources.sampled root) ⟨fulu, range.2⟩
  -- At Deneb and Electra, the blobs and proofs of the block, checked as one batch.
  --
  -- Proof `i` shows that blob `i` matches commitment `i`, as EIP-4844 specifies.
  else
    let some (blobs, proofs) := sources.blobsAndProofs root | throw (.blobsUnavailable root)
    (verifyBlobKzgProofBatch sources.setup blobs
      ((block.body.blobKzgCommitments range).data.map (·.bytes))
      (proofs.map (·.bytes))).mapError .kzg

/-- Check that the data of a block is available.

Before Deneb a block has no blobs, and the check passes.

From Gloas the data comes with the payload, so the check of the block passes. -/
def validateDataAvailability (config : Config) (sources : BlockSources preset fork)
    (block : BeaconBlock preset fork) (blockRoot : Root) : Except ForkChoiceError Unit := do
  -- From Gloas the check of the block passes, and before Deneb too.
  if gloas : .glamsterdam ≤ fork then pure ()
  -- From Deneb to Fulu the data of the block is available.
  else if deneb : .dencun ≤ fork then
    unless ← isDataAvailable config sources block blockRoot ⟨deneb, Nat.lt_of_not_le gloas⟩ do
      throw (if .fusaka ≤ fork then .invalidColumns blockRoot else .blobsNotMatching blockRoot)

/-- The number of slots between the start of the epoch of a slot and the slot. -/
def computeSlotsSinceEpochStart (preset : Preset) (slot : Slot) : Except ArithError Slot := do
  -- `s - e * SLOTS_PER_EPOCH`, for the slot `s` and its epoch `e`.
  return slot - (← computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot))

/-- The first slot whose state fixes the proposer shuffling of an epoch. -/
def computeShufflingLookaheadStartSlot (preset : Preset) (epoch : Epoch) : Except ArithError Slot :=
  -- For the epoch `e`, the first slot of epoch `e - MIN_SEED_LOOKAHEAD`, or of epoch 0.
  computeStartSlotAtEpoch preset (saturatingSub epoch preset.MIN_SEED_LOOKAHEAD)

/-- The slot of the block whose root fixes the proposer shuffling of an epoch. -/
def computeShufflingDependentSlot (preset : Preset) (epoch : Epoch) : Except ArithError Slot := do
  -- The slot before the first slot of the lookahead of the epoch, or 0 when that slot is 0.
  return saturatingSub (← computeShufflingLookaheadStartSlot preset epoch) 1

/-- The latest votes after one more vote of a validator.

An equivocator keeps no vote.

A vote replaces another only when it is newer: a later epoch before Gloas, a later slot from Gloas.

Across Gloas it is newer with a later epoch. -/
def recordVote (preset : Preset) (equivocating : List ValidatorIndex)
    (message : ForkedLatestMessage) (messages : Std.TreeMap ValidatorIndex ForkedLatestMessage)
    (index : ValidatorIndex) : Std.TreeMap ValidatorIndex ForkedLatestMessage :=
  -- An equivocator keeps no vote.
  if equivocating.contains index then messages
  else match messages[index]? with
    -- A newer vote replaces the old one: a later epoch before Gloas, a later slot from Gloas.
    --
    -- Across Gloas a later epoch.
    | some old => if message.replaces preset old then messages.insert index message else messages
    -- A first vote is kept.
    | none => messages.insert index message

/-- The positions of a validator in a payload committee, in committee order.

A validator may hold several positions, since the committee may draw it more than once. -/
def ptcPositions (committee : PayloadTimelinessCommittee preset fork)
    (validator : ValidatorIndex) : List (Fin (ptcSize preset fork).toNat) :=
  -- Each position whose member is the validator.
  (List.finRange _).filter (committee[·] = validator)

/-- The votes of a payload committee on one payload, with a value at the given positions.

A position past the votes of the block is an error. -/
def setPtcVotes (root : Root) (votes : Array (Option Bool)) (value : Bool) :
    List Nat → Except ForkChoiceError (Array (Option Bool))
  | [] => pure votes
  -- The vote at each position becomes the value, in turn.
  | position :: rest =>
    if within : position < votes.size then
      setPtcVotes root (votes.set position (some value) within) value rest
    else throw (.ptcPositionOutOfRange root position)

/-- The state of a dependent block at the first slot of a lookahead.

A state at or after that slot is kept as it is. -/
def lookaheadState (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (firstSlot : Slot) : Except ForkChoiceError (BeaconState preset fork) :=
  -- A state before the first slot of the lookahead advances to it.
  if state.slot < firstSlot then (processSlots config checks state firstSlot).mapError .transition
  else pure state

/-- The state of a block at the fork of a rule, for a later slot of that fork.

A state of that fork is kept as it is.

A state of an earlier fork is advanced to the slot, across the upgrades on the way.

The state then reached must be of the fork of the rule, else it is an error.

A state of a later fork is an error. -/
def forkedStateAt (config : Config) (fork : Fork) (checks : SignatureChecks) (root : Root)
    (forked : ForkedBeaconState preset) (slot : Slot) :
    Except ForkChoiceError (BeaconState preset fork) :=
  match forked.get? fork with
  | some state => pure state
  | none =>
    if forked.fork < fork then do
      -- The slots up to the slot, with the upgrades due at each.
      let advanced ← (processSlotsAcross config checks forked slot).mapError .transition
      match advanced.get? fork with
      | some state => pure state
      | none => throw (.blockStateOfOtherFork root advanced.fork)
    else throw (.blockStateOfOtherFork root forked.fork)

/-- The state of the parent of a block or a bid, advanced through the empty slots up to its slot.

A state of the fork of the rule runs its slots.

One of an earlier fork also crosses the upgrades, and must reach the fork of the rule. -/
def parentStateAtSlot (config : Config) (fork : Fork) (checks : SignatureChecks)
    (parentRoot : Root) (parentState : ForkedBeaconState preset) (slot : Slot) :
    Except ForkChoiceError (BeaconState preset fork) :=
  match parentState.get? fork with
  | some state => (processSlots config checks state slot).mapError .transition
  | none => forkedStateAt config fork checks parentRoot parentState slot

/-- Where an attestation reaches the fork choice from: the wire or a block.

From PQ a block also gives its root. -/
inductive AttestationSource (fork : Fork) where
  /-- From the wire. -/
  | wire
  /-- From a block, with the root of that block from PQ. -/
  | block (root : Since .pq fork Root)

/-- Whether an attestation comes from a block. -/
def AttestationSource.isFromBlock : AttestationSource fork → Bool
  | .wire => false
  | .block _ => true

/-- Whether EIP-8560 allows the attester slashings of a block.

From Fulu to PQ, a block of `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later must carry none.

EIP-8560 ends the pause at PQ, which it calls Izar.

EIP-8560 states the pause in §Blocks and §Activation and End.

The Fulu fork choice specification checks it in §Modified `on_block`. -/
def attesterSlashingsAllowed (config : Config) (block : BeaconBlock preset fork) : Bool :=
  -- Before Fulu, from PQ, or before the epoch, or with no attester slashing.
  !(decide (.fusaka ≤ fork ∧ fork < .pq)) ||
    computeEpochAtSlot preset block.slot < config.ATTESTER_SLASHINGS_DISABLED_EPOCH ||
    block.body.attesterSlashings.data.isEmpty

namespace Store

variable (config : Config) (store : Store preset)

/-- The store with each checkpoint replaced when the new one has a greater epoch. -/
def updateCheckpoints (justified finalized : Checkpoint) : Store preset :=
  -- The justified checkpoint, then the finalized one, each when its epoch is greater.
  let store := if store.justifiedCheckpoint.epoch < justified.epoch then
    { store with justifiedCheckpoint := justified } else store
  if store.finalizedCheckpoint.epoch < finalized.epoch then
    { store with finalizedCheckpoint := finalized } else store

/-- The store with each unrealized checkpoint replaced when the new one has a greater epoch. -/
def updateUnrealizedCheckpoints (justified finalized : Checkpoint) : Store preset :=
  -- The unrealized justified checkpoint, then the finalized one, each when its epoch is greater.
  let store := if store.unrealizedJustifiedCheckpoint.epoch < justified.epoch then
    { store with unrealizedJustifiedCheckpoint := justified } else store
  if store.unrealizedFinalizedCheckpoint.epoch < finalized.epoch then
    { store with unrealizedFinalizedCheckpoint := finalized } else store

/-- The store with the checkpoints that a block would reach at the end of its epoch. -/
def computePulledUpTip (fork : Fork) (blockRoot : Root) :
    Except ForkChoiceError (Store preset) := do
  -- The state after the block runs the justification and finalization of an epoch.
  let state ← store.blockState fork blockRoot
  let state ← (processJustificationAndFinalization config state).mapError .transition
  -- The store records the justified checkpoint of that state as the unrealized justification.
  let store := { store with
    unrealizedJustifications :=
      store.unrealizedJustifications.insert blockRoot state.currentJustifiedCheckpoint }
  -- The unrealized checkpoints of the store move when these are newer.
  let store :=
    store.updateUnrealizedCheckpoints state.currentJustifiedCheckpoint state.finalizedCheckpoint
  -- A block of an epoch before the current epoch of the store also moves its checkpoints.
  let blockEpoch := computeEpochAtSlot preset (← store.block blockRoot).slot
  if blockEpoch < (← store.getCurrentStoreEpoch config) then
    return store.updateCheckpoints state.currentJustifiedCheckpoint state.finalizedCheckpoint
  return store

/-- The store at a later time in the same or the next slot. -/
def onTickPerSlot (timeMs : UInt64) : Except ForkChoiceError (Store preset) := do
  -- The slot before the tick is read, then the time of the store moves.
  let previousSlot ← store.getCurrentSlot config
  let store := { store with timeMs }
  let currentSlot ← store.getCurrentSlot config
  -- A new slot drops the proposer boost: its root becomes 32 zero bytes.
  let store := if previousSlot < currentSlot then
    { store with proposerBoostRoot := Vector.replicate 32 0 } else store
  -- A new slot that starts an epoch makes the unrealized checkpoints those of the store.
  if previousSlot < currentSlot ∧
      (← (computeSlotsSinceEpochStart preset currentSlot).mapError .arith) = 0 then
    return store.updateCheckpoints store.unrealizedJustifiedCheckpoint
      store.unrealizedFinalizedCheckpoint
  return store

/-- How far the clock of the store is from a slot, which each step of a catch-up lowers. -/
def slotsUntil (slot : Slot) : Nat :=
  -- The target slot less the current slot, truncated at 0, or 0 without a current slot.
  match store.getCurrentSlot config with
  | .ok current => slot.toNat - current.toNat
  | .error _ => 0

/-- The store ticked at the start of each slot up to a slot.

A tick that does not move the clock to a later slot is an error, so that the loop ends.

That cannot happen, since the start of a slot falls in that slot. -/
def tickToSlot (start : Store preset) (tickSlot : Slot) :
    Except ForkChoiceError (Store preset) := do
  let current ← start.getCurrentSlot config
  -- While the current slot `c` is before the target, the store ticks at the start of `c + 1`.
  if current < tickSlot then
    let next ← (addChecked current 1).mapError .arith
    let nextTimeMs ← (computeTimeAtSlotMs config start.genesisTimeMs next).mapError .arith
    let ticked ← start.onTickPerSlot config nextTimeMs
    -- The loop runs as a recursion on the slots left, which each tick lowers.
    if _closer : ticked.slotsUntil config tickSlot < start.slotsUntil config tickSlot then
      tickToSlot ticked tickSlot
    else throw (.tickNotAdvancing current)
  else return start
termination_by start.slotsUntil config tickSlot

/-- The store at a time: each slot passed is ticked at its start, then the time is set. -/
def onTick (timeMs : UInt64) : Except ForkChoiceError (Store preset) := do
  -- The slot of the time, each slot before it ticked at its start, then the time itself.
  let tickSlot ← (computeSlotAtTimeMs config store.genesisTimeMs timeMs).mapError .arith
  (← tickToSlot config store tickSlot).onTickPerSlot config timeMs

/-- Check that the target of an attestation is in the current epoch or the one before. -/
def validateTargetEpochAgainstCurrentTime (attestation : Attestation preset fork) :
    Except ForkChoiceError Unit := do
  let target := attestation.data.target
  -- The target epoch is the current epoch `e` of the store, or `e - 1` when `e` is positive.
  let currentEpoch ← store.getCurrentStoreEpoch config
  let previousEpoch := saturatingSub currentEpoch 1
  unless target.epoch = currentEpoch ∨ target.epoch = previousEpoch do
    throw (.targetEpochNotRecent target.epoch currentEpoch)

/-- Check the vote of an attestation on the payload of its block, from Gloas.

The index of the attestation is that vote: 1 when the payload is present, else 0.

[EIP-7732] gives the index that meaning.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/
def validatePayloadVote (attestation : Attestation preset fork)
    (voted : ForkedBeaconBlock preset) : Except ForkChoiceError Unit :=
  let index := attestation.data.index
  -- The index is 0 or 1.
  if index ≠ 0 ∧ index ≠ 1 then throw (.invalidAttestationIndex index)
  -- It is 0 in the slot of the block.
  else if voted.slot = attestation.data.slot ∧ index ≠ 0 then
    throw (.sameSlotPayloadVote attestation.data.beaconBlockRoot)
  -- An index of 1 needs the payload of the block verified in the store.
  else if index = 1 ∧ !store.isPayloadVerified attestation.data.beaconBlockRoot then
    throw (.payloadNotVerified attestation.data.beaconBlockRoot)
  else pure ()

/-- The root that fixes the shuffling of an epoch, in the chain of a block. -/
def getShufflingDependentRoot (fork : Fork) (root : Root) (epoch : Epoch) :
    Except ForkChoiceError Root := do
  -- The root of the ancestor of the block at the dependent slot of the epoch.
  let slot ← (computeShufflingDependentSlot preset epoch).mapError .arith
  return (← store.getAncestor fork ⟨root, .pending⟩ slot).root

/-- From PQ, check that a block and the target of one of its attestations share a shuffling.

Before PQ, or from the wire, the check passes. -/
def validateBlockShuffling (attestation : Attestation preset fork)
    (source : AttestationSource fork) : Except ForkChoiceError Unit :=
  match source with
  | .wire => pure ()
  | .block root =>
    if pq : .pq ≤ fork then do
      -- The proof of the block covers the committees of the block.
      --
      -- The fork choice credits the vote to the committees of the target.
      --
      -- So both have one dependent root for the shuffling of the target epoch.
      let target := attestation.data.target
      let blockDependentRoot ← store.getShufflingDependentRoot fork (root pq) target.epoch
      let targetDependentRoot ← store.getShufflingDependentRoot fork target.root target.epoch
      if blockDependentRoot ≠ targetDependentRoot then
        throw (.shufflingMismatch blockDependentRoot targetDependentRoot)
    else pure ()

/-- Check that an attestation can count in the fork choice now.

An attestation from a block skips the check of its epoch against the clock. -/
def validateOnAttestation (attestation : Attestation preset fork) (isFromBlock : Bool) :
    Except ForkChoiceError Unit := do
  let target := attestation.data.target
  -- From the wire, the target epoch is the current or the previous epoch of the store.
  unless isFromBlock do store.validateTargetEpochAgainstCurrentTime config attestation
  -- The target epoch is the epoch of the slot of the attestation.
  if target.epoch ≠ computeEpochAtSlot preset attestation.data.slot then
    throw (.targetEpochMismatch target.epoch (computeEpochAtSlot preset attestation.data.slot))
  -- The target block and the voted block are known.
  discard <| store.block target.root
  let voted ← store.block attestation.data.beaconBlockRoot
  -- The voted block is not after the slot of the attestation.
  if attestation.data.slot < voted.slot then
    throw (.futureVote attestation.data.beaconBlockRoot attestation.data.slot voted.slot)
  -- From Gloas the index is a valid vote on the payload of the voted block.
  if .glamsterdam ≤ fork then store.validatePayloadVote attestation voted
  -- The target is the checkpoint block of the chain of the vote, at the target epoch.
  let checkpointRoot ← store.getCheckpointBlock fork attestation.data.beaconBlockRoot target.epoch
  if target.root ≠ checkpointRoot then
    throw (.targetNotCheckpointBlock target.root checkpointRoot)
  -- The attestation counts only from slot `a + 1`, for its slot `a`.
  let due ← (addChecked attestation.data.slot 1).mapError .arith
  let currentSlot ← store.getCurrentSlot config
  if currentSlot < due then throw (.attestationNotYetDue attestation.data.slot currentSlot)

/-- The state after a block at the fork of a rule, for a later slot of that fork.

A state of that fork is read as it is.

A state of an earlier fork is advanced to the slot, across the upgrades on the way.

The state then reached must be of the fork of the rule, else it is an error. -/
def blockStateAcross (fork : Fork) (checks : SignatureChecks) (root : Root) (slot : Slot) :
    Except ForkChoiceError (BeaconState preset fork) := do
  let forked ← store.forkedBlockState root
  forkedStateAt config fork checks root forked slot

/-- The state after a block, with its fork, advanced to the start of an epoch when it is earlier.

A state before the start of the epoch crosses the upgrades on the way, to the fork of the epoch.

A state at or after that start keeps the fork of its block. -/
def forkedBlockStateAtEpoch (checks : SignatureChecks) (root : Root) (epoch : Epoch) :
    Except ForkChoiceError (ForkedBeaconState preset) := do
  -- Let `e` be the epoch.
  --
  -- The state after the block, advanced to slot `e * SLOTS_PER_EPOCH` when it is earlier.
  let forked ← store.forkedBlockState root
  let start ← (computeStartSlotAtEpoch preset epoch).mapError .arith
  if forked.state.slot < start then
    (processSlotsAcross config checks forked start).mapError .transition
  else pure forked

/-- The state of a block at the fork of a rule, advanced to the start of an epoch if earlier.

A state of an earlier fork crosses the upgrades on the way.

EthLib's choice: a state that then reaches another fork is an error.

The source reads the state of that fork there. -/
def blockStateAtEpoch (fork : Fork) (checks : SignatureChecks) (root : Root) (epoch : Epoch) :
    Except ForkChoiceError (BeaconState preset fork) := do
  let forked ← store.forkedBlockStateAtEpoch config checks root epoch
  -- The state, when it is of the fork of the rule.
  match forked.get? fork with
  | some state => pure state
  | none => throw (.blockStateOfOtherFork root forked.fork)

/-- The state of a checkpoint, with its fork: the state of its block, advanced to its epoch.

A state before the start of the epoch crosses the upgrades on the way, to the fork of the epoch.

So an attestation whose target epoch is before its own fork may read a state of the earlier fork.

A state the store holds already is kept, whatever its fork. -/
def computeCheckpointState (checks : SignatureChecks) (target : Checkpoint) :
    Except ForkChoiceError (ForkedBeaconState preset) :=
  -- The state of the checkpoint's block, advanced to the start of the checkpoint's epoch.
  store.forkedBlockStateAtEpoch config checks target.root target.epoch

/-- The store with the state of a checkpoint, with its fork, unless it holds one already. -/
def storeTargetCheckpointState (checks : SignatureChecks) (target : Checkpoint) :
    Except ForkChoiceError (Store preset) := do
  -- A checkpoint whose state the store holds keeps it.
  if store.checkpointStates.contains target then return store
  let state ← store.computeCheckpointState config checks target
  return { store with checkpointStates := store.checkpointStates.insert target state }

/-- The store with the vote of an attestation as the latest vote of its validators.

An equivocator keeps no vote.

A vote replaces another only with a later target epoch before Gloas, and a later slot from Gloas. -/
def updateLatestMessages (attestingIndices : List ValidatorIndex)
    (attestation : Attestation preset fork) : Store preset :=
  -- Each attester in turn records the vote of the attestation.
  let message : ForkedLatestMessage := ⟨fork, LatestMessage.ofAttestation attestation⟩
  let latestMessages :=
    attestingIndices.foldl (recordVote preset store.equivocatingIndices message)
      store.latestMessages
  { store with latestMessages }

/-- The store after an attestation, from the wire or from a block.

The attestation must be valid in the state of its target, with its signature before PQ.

From PQ it carries no signature, and only needs one attester.

From PQ one from a block must also share the shuffling of its target with that block.

Its committees must be those of its slot, with one bit for each member, as blocks require.

From Electra each of them must also have an attester.

They are read in the state of its target, whose committees also give its signers.

Otherwise an index past the count of committees of its slot could name one of a later slot. -/
def onAttestation (checks : SignatureChecks) (attestation : Attestation preset fork)
    (source : AttestationSource fork) : Except ForkChoiceError (Store preset) := do
  -- The attestation can count now.
  store.validateOnAttestation config attestation source.isFromBlock
  -- From PQ, one from a block uses the shuffling of its target.
  store.validateBlockShuffling attestation source
  -- The state of its target checkpoint, stored once.
  let store ← store.storeTargetCheckpointState config checks attestation.data.target
  -- That state is read at its own fork.
  let ⟨_, targetState⟩ ← store.checkpointState attestation.data.target
  -- Its committees are those of its slot, one bit for each member, read in that state.
  (checkAttestationCommittees config targetState attestation).mapError .transition
  if before : fork < .pq then
    -- Before PQ its indexed form is valid in that state, with its signature.
    let indexed ← (getIndexedAttestation config targetState attestation (.absent before)).mapError
      .accessor
    unless ← (isValidIndexedAttestation config checks targetState indexed).mapError .transition do
      throw (.invalidIndexedAttestation attestation.data)
    -- Its attesters record its vote.
    return store.updateLatestMessages indexed.attestingIndices.data.toList attestation
  else
    -- From PQ it carries no signature, and it needs one attester at least.
    --
    -- Gossip checks the proof of an attestation from the wire.
    --
    -- The proof of a block covers the attestations of the block.
    let attesters ← (getAttestingIndices config targetState attestation).mapError .accessor
    if attesters = [] then throw (.invalidIndexedAttestation attestation.data)
    -- Its attesters record its vote.
    return store.updateLatestMessages attesters attestation

/-- Check an attester slashing: its two votes are slashable together. -/
def validateOnAttesterSlashing (checks : SignatureChecks)
    (slashing : AttesterSlashing preset fork) :
    Except ForkChoiceError Unit := do
  -- The data of the two attestations break a slashing condition of Casper FFG.
  unless isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data do
    throw (.notSlashable slashing.attestation1.data slashing.attestation2.data)
  -- Both attestations are valid in the state of the justified block, read at its own fork.
  let ⟨_, state⟩ ← store.forkedBlockState store.justifiedCheckpoint.root
  unless ← (isValidIndexedAttestation config checks state slashing.attestation1).mapError
      .transition do
    throw (.invalidIndexedAttestation slashing.attestation1.data)
  unless ← (isValidIndexedAttestation config checks state slashing.attestation2).mapError
      .transition do
    throw (.invalidIndexedAttestation slashing.attestation2.data)

/-- The store with the validators in both attestations of a slashing among the equivocators. -/
def addEquivocators (slashing : AttesterSlashing preset fork) : Store preset :=
  -- The indices in both attestations, each added once to the equivocators.
  let second := slashing.attestation2.attestingIndices.data.toList
  let indices := slashing.attestation1.attestingIndices.data.toList.filter (· ∈ second)
  let equivocatingIndices := indices.foldl (init := store.equivocatingIndices) fun known i =>
    if known.contains i then known else known ++ [i]
  { store with equivocatingIndices }

/-- The store after a valid attester slashing: the validators in both attestations equivocate. -/
def onAttesterSlashing (checks : SignatureChecks) (slashing : AttesterSlashing preset fork) :
    Except ForkChoiceError (Store preset) := do
  store.validateOnAttesterSlashing config checks slashing
  return store.addEquivocators slashing

/-- Check a vote of the payload committee from the wire: it is for the current slot, and signed.

Before PQ the signature is checked as an indexed vote with the validator as its only signer.

From PQ blocks no longer carry the votes of the committee, as [EIP-8530][eip-8530] says.

So there is no indexed vote, and the leanXMSS check verifies the signature of the validator.

The state may be of an earlier fork than the vote.

EthLib's choice: a vote before PQ on a state from PQ fails.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#removed-features
-/
def validatePtcMessage {stateFork : Fork} (checks : SignatureChecks)
    (state : BeaconState preset stateFork) (message : PayloadAttestationMessage fork)
    (bound : 0 < (ptcSize preset stateFork).toNat) : Except ForkChoiceError Unit := do
  -- The vote is for the current slot.
  let currentSlot ← store.getCurrentSlot config
  if message.data.slot ≠ currentSlot then
    throw (.ptcVoteNotCurrent message.data.slot currentSlot)
  let valid ← if before : fork < .pq then
    -- EthLib's choice: a vote before PQ checks against a state before PQ, else it fails.
    --
    -- Committees before PQ all have the same size, so the bound holds for the indexed vote.
    if stateBefore : stateFork < .pq then
      -- Its signature is valid as an indexed vote with the validator as its only signer.
      let indexed : IndexedPayloadAttestation preset :=
        { attestingIndices := ⟨#[message.validatorIndex], by
            simpa [ptcSize_of_lt_pq stateBefore] using Nat.succ_le_of_lt bound⟩
          data := message.data
          signature := message.signature before }
      (isValidIndexedPayloadAttestation config checks state indexed).mapError .transition
    else throw (.blockStateOfOtherFork message.data.beaconBlockRoot stateFork)
  else do
    -- From PQ, the validator signed the vote under `DOMAIN_PTC_ATTESTER` at the epoch of its slot.
    let validator ← (getValidator state message.validatorIndex).mapError .accessor
    let domain ← (getDomain config state DOMAIN_PTC_ATTESTER
      (some (computeEpochAtSlot preset message.data.slot))).mapError .accessor
    let signingRoot ← (computeSigningRoot message.data domain).mapError .ssz
    pure (checks.verifyAt validator.pubkey validator.xmssPubkey signingRoot message.signature
      message.xmssSignature)
  unless valid do
    throw (.invalidPayloadAttestation message.validatorIndex message.data.slot)

/-- The store with both votes of a payload vote at the given positions, for its block.

The store must hold votes for that block, with each position within them. -/
def recordPtcVotes (data : PayloadAttestationData)
    (positions : List (Fin (ptcSize preset fork).toNat)) :
    Except ForkChoiceError (Store preset) := do
  -- The votes on the timeliness and the data availability of the payload of the block.
  --
  -- At each position, the first records whether the payload is present.
  --
  -- The second records whether its blob data is available.
  let root := data.beaconBlockRoot
  let positions := positions.map (·.val)
  let timeliness ← ptcVotes store.payloadTimelinessVote root
  let availability ← ptcVotes store.payloadDataAvailabilityVote root
  let timeliness ← setPtcVotes root timeliness data.payloadPresent positions
  let availability ← setPtcVotes root availability data.blobDataAvailable positions
  -- The new maps are built here, once, so that a read of a field does not insert again.
  let timelinessVotes := store.payloadTimelinessVote.insert root timeliness
  let availabilityVotes := store.payloadDataAvailabilityVote.insert root availability
  return { store with
    payloadTimelinessVote := timelinessVotes
    payloadDataAvailabilityVote := availabilityVotes }

/-- The store after a vote of a member of the payload committee, from Gloas.

The store must hold the state after the block that the vote names, at a fork from Gloas.

That state is read at its own fork.

It is earlier than the fork of the vote when a block of a later fork carries votes for its parent.

Before PQ, a vote from a block skips the checks of the wire, since the block checked it.

From PQ a vote always comes from the wire, so both checks run whatever the flag says.

The rule exists from Gloas, but the committee is read at the fork of that state. -/
def onPayloadAttestationMessage (checks : SignatureChecks) (_gloas : .glamsterdam ≤ fork)
    (message : PayloadAttestationMessage fork) (isFromBlock : Bool) :
    Except ForkChoiceError (Store preset) := do
  -- The state after the block that the vote names, at its own fork.
  let root := message.data.beaconBlockRoot
  let ⟨stateFork, state⟩ ← store.forkedBlockState root
  -- A vote for another slot than that of the block it names changes nothing.
  if message.data.slot ≠ state.slot then pure store else
  -- The state keeps the committees from Gloas.
  if stateGloas : .glamsterdam ≤ stateFork then
    -- The validator holds at least one position in the committee of that slot.
    let ptc ← (getPtc config state stateGloas message.data.slot).mapError .accessor
    let positions := ptcPositions ptc message.validatorIndex
    let first ← positions.head?.elim (throw (.notInPtc message.validatorIndex)) pure
    -- A vote from the wire is for the current slot, with a valid signature.
    --
    -- Before PQ a vote from a block skips this, and from PQ every vote is from the wire.
    let () ← if isFromBlock ∧ fork < .pq then pure () else
      store.validatePtcMessage config checks state message first.pos
    -- The vote sets both votes of the validator, at each of its positions.
    store.recordPtcVotes message.data positions
  else throw (.blockStateOfOtherFork root stateFork)

/-- The store after the votes of the payload committee that a block carries, from Gloas.

Each signer of each aggregate votes in turn, as a vote from a block.

The state is the one after the block. -/
def notifyPtcMessages (checks : SignatureChecks) (gloas : .glamsterdam ≤ fork)
    (state : BeaconState preset fork) (attestations : List (PayloadAttestation preset)) :
    Except ForkChoiceError (Store preset) := do
  -- Each signer of each aggregate votes in turn, as a vote from a block.
  --
  -- A vote from a block is not checked again, so its signature is all zero bytes.
  attestations.foldlM (init := store) fun store attestation => do
    let indexed ← (getIndexedPayloadAttestation config state gloas attestation).mapError .accessor
    indexed.attestingIndices.data.toList.foldlM (init := store) fun store index =>
      store.onPayloadAttestationMessage config checks gloas
        { validatorIndex := index, data := attestation.data
          signature := fun _ => Vector.replicate 96 0
          xmssSignature := fun _ => Vector.replicate _ 0 }
          true

/-- The store with whether a block arrived in its own slot, before the attestations are due.

From Gloas it also records whether the block came before the votes of the payload committee. -/
def recordBlockTimeliness (fork : Fork) (root : Root) : Except ForkChoiceError (Store preset) := do
  let block ← store.block root
  -- The block is timely when it arrives in its slot, before the attestations are due.
  let timeIntoSlotMs ← store.getTimeIntoSlotMs config
  let attestationThresholdMs ← (getAttestationDueMs config fork).mapError .arith
  let isCurrentSlot := (← store.getCurrentSlot config) = block.slot
  let isTimely := isCurrentSlot ∧ timeIntoSlotMs < attestationThresholdMs
  let store := { store with blockTimeliness := store.blockTimeliness.insert root (decide isTimely) }
  -- From Gloas, also whether it came before the payload attestations were due.
  if .glamsterdam ≤ fork then
    let ptcThresholdMs ← (getPayloadAttestationDueMs config).mapError .arith
    let isPtcTimely := isCurrentSlot ∧ timeIntoSlotMs < ptcThresholdMs
    let ptcTimeliness := store.ptcTimeliness.insert root (decide isPtcTimely)
    return { store with ptcTimeliness := ptcTimeliness }
  else return store

/-- From Gloas: whether a block may be the last block at or before a slot, on some branch.

Every other block gives false. -/
def isValidDependentRoot (fork : Fork) (root : Root) (dependentSlot : Slot) :
    Except ForkChoiceError Bool := do
  -- It may be when it is the head of the fork choice.
  if root = (← store.getHead config fork).root then return true
  -- It may also be when a known block after the slot has it as parent.
  return store.blocks.toList.any fun (_, block) =>
    block.parentRoot = root ∧ dependentSlot < block.slot

/-- The store with a new block boosted when the boost applies. -/
def updateProposerBoostRoot (fork : Fork) (head root : Root) :
    Except ForkChoiceError (Store preset) := do
  -- The block is first: no block of the slot holds the boost yet.
  let isFirstBlock := store.proposerBoostRoot = Vector.replicate 32 0
  -- The block is timely.
  let isTimely ← match store.blockTimeliness[root]? with
    | some timely => pure timely
    | none => throw (.unknownBlockTimeliness root)
  -- The block and the head have one dependent root for the proposer shuffling of the epoch.
  let epoch ← store.getCurrentStoreEpoch config
  let headDependentRoot ← store.getShufflingDependentRoot fork head epoch
  let blockDependentRoot ← store.getShufflingDependentRoot fork root epoch
  -- All three hold: the block takes the boost.
  if isTimely ∧ isFirstBlock ∧ headDependentRoot = blockDependentRoot then
    return { store with proposerBoostRoot := root }
  return store

/-- From Gloas: check that the payload of the parent of a block is kept when the block builds on it.

Before Gloas a block holds its own payload, and the check passes. -/
def validateParentPayload (block : BeaconBlock preset fork) : Except ForkChoiceError Unit :=
  if .glamsterdam ≤ fork then do
    -- A block that builds on the full parent node needs the payload of the parent verified.
    let full ← store.isParentNodeFull fork ⟨fork, block⟩
    if full ∧ !store.isPayloadVerified block.parentRoot then
      throw (.payloadNotVerified block.parentRoot)
  else pure ()

/-- Check a new signed block, and return the state after it.

The state after the parent may be of an earlier fork: the transition upgrades it on the way. -/
def validateOnBlock (checks : SignatureChecks) (sources : BlockSources preset fork)
    (signed : SignedBeaconBlock preset fork) (blockRoot : Root) :
    Except ForkChoiceError (BeaconState preset fork) := do
  let block := signed.message
  -- The state after the parent is known, with its fork.
  let preState ← store.forkedBlockState block.parentRoot
  -- From Gloas, a block that builds on the payload of its parent needs that payload kept.
  store.validateParentPayload block
  -- The block is not from the future: its slot is at most the current slot.
  let currentSlot ← store.getCurrentSlot config
  if currentSlot < block.slot then throw (.futureBlock block.slot currentSlot)
  -- It is after the first slot of the finalized epoch.
  let finalizedSlot ←
    (computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch).mapError .arith
  if block.slot ≤ finalizedSlot then throw (.blockNotAfterFinalized block.slot finalizedSlot)
  -- Its chain holds the finalized block, at the finalized epoch.
  let finalizedCheckpointBlock ←
    store.getCheckpointBlock fork block.parentRoot store.finalizedCheckpoint.epoch
  if store.finalizedCheckpoint.root ≠ finalizedCheckpointBlock then
    throw (.notDescendantOfFinalized blockRoot)
  -- From Fulu to PQ, no block from `ATTESTER_SLASHINGS_DISABLED_EPOCH` has an attester slashing.
  unless attesterSlashingsAllowed config block do throw (.attesterSlashingsDisabled blockRoot)
  -- At Deneb, Electra and Fulu its data is available.
  validateDataAvailability config sources block blockRoot
  -- The state transition accepts the block, with its signatures and its state root.
  --
  -- It runs the slots up to the block, with the upgrades on the way, as the source's slots do.
  let state ←
    (stateTransitionAcross config checks sources.engine preState signed true).mapError .transition
  -- At Bellatrix the block with the first payload of the chain follows a terminal block.
  if bellatrix : fork = .bellatrix then
    have range : .bellatrix ≤ fork ∧ fork < .glamsterdam := by subst bellatrix; decide
    let mergeBlock : Bool := match preState.get? fork with
      | some parentState => isMergeTransitionBlock parentState block.body range
      -- EthLib's choice: a parent state before Bellatrix has no payload header.
      --
      -- The source reads that header unguarded, so it leaves that case open.
      --
      -- The upgrade to Bellatrix sets the empty header, and the slots keep it.
      --
      -- So the block is the merge block when its payload is not empty.
      --
      -- A parent of a later fork has already failed the transition.
      | none => block.body.executionPayload range != .empty preset fork
    if mergeBlock then validateMergeBlock config sources.powBlock block range
  return state

/-- From Gloas: the store with no vote yet of the payload committee on a new block.

The votes that the block carries name its parent.

From PQ the block carries none.

The state after the block finds their members.

Before Gloas the store is unchanged. -/
def recordBlockPtcVotes (checks : SignatureChecks) (signed : SignedBeaconBlock preset fork)
    (blockRoot : Root) (state : BeaconState preset fork) :
    Except ForkChoiceError (Store preset) :=
  if gloas : .glamsterdam ≤ fork then
    -- No vote yet at any position, on the timeliness and on the data availability of the block.
    let noVotes := Array.replicate (ptcSize preset fork).toNat none
    let timelinessVotes := store.payloadTimelinessVote.insert blockRoot noVotes
    let availabilityVotes := store.payloadDataAvailabilityVote.insert blockRoot noVotes
    let store := { store with
      payloadTimelinessVote := timelinessVotes
      payloadDataAvailabilityVote := availabilityVotes }
    -- The votes of the committee that the block carries then go through their handler.
    --
    -- From PQ the block carries none.
    store.notifyPtcMessages config checks gloas state signed.message.body.payloadVotes.toList
  else pure store

/-- The store with a new block, the state after it, and the updates that the block brings. -/
def addBlock (checks : SignatureChecks) (sources : BlockSources preset fork)
    (signed : SignedBeaconBlock preset fork) (blockRoot : Root) :
    Except ForkChoiceError (Store preset) := do
  -- The block passes its checks, with the state after it.
  let state ← store.validateOnBlock config checks sources signed blockRoot
  -- The head before the block, for the boost, under the rules of the fork of the current epoch.
  let head ←
    store.getHead config (config.consensusForkAtEpoch (← store.getCurrentStoreEpoch config))
  -- The store keeps the block and the state after it.
  let store := { store with
    blocks := store.blocks.insert blockRoot ⟨fork, signed.message⟩
    blockStates := store.blockStates.insert blockRoot ⟨fork, state⟩ }
  -- From Gloas, the votes of the payload committee.
  let store ← store.recordBlockPtcVotes config checks signed blockRoot state
  -- Then its timeliness and the boost.
  let store ← store.recordBlockTimeliness config fork blockRoot
  let store ← store.updateProposerBoostRoot config fork head.root blockRoot
  -- Then the checkpoints of its state, and those it would reach at the end of its epoch.
  let store := store.updateCheckpoints state.currentJustifiedCheckpoint state.finalizedCheckpoint
  store.computePulledUpTip config fork blockRoot

/-- The store after a signed block: a known block changes nothing, and a new one is added. -/
def onBlock (checks : SignatureChecks) (sources : BlockSources preset fork)
    (signed : SignedBeaconBlock preset fork) : Except ForkChoiceError (Store preset) := do
  -- A block whose root the store holds changes nothing.
  let blockRoot ← (SszType.hashTreeRoot signed.message).mapError .ssz
  if store.blocks.contains blockRoot then pure store
  else store.addBlock config checks sources signed blockRoot

/-- From Gloas: check that the node gets the data of the payload of a block.

It must get every column that it samples, each valid against the commitments of the bid. -/
def validatePayloadData (config : Config) (sources : BlockSources preset fork) (root : Root)
    (bid : ExecutionPayloadBid preset fork) :
    Except ForkChoiceError Unit := do
  -- Unless the bid has no blob, each sampled column is returned.
  --
  -- Each returned column at a sampled index is valid against the bid.
  unless ← isSampledPayloadDataAvailable config sources root bid (sources.sampled root) do
    throw (.invalidColumns root)

/-- The store after a signed envelope, from Gloas: the payload of its block is then verified. -/
def onExecutionPayloadEnvelope (checks : SignatureChecks) (sources : BlockSources preset fork)
    (gloas : .glamsterdam ≤ fork) (signed : SignedExecutionPayloadEnvelope preset fork) :
    Except ForkChoiceError (Store preset) := do
  let root := signed.message.beaconBlockRoot
  -- The store holds the state after the block that the envelope names.
  let state ← store.blockState fork root
  -- The node gets the data of the payload, against the bid that this state holds.
  validatePayloadData config sources root (state.latestExecutionPayloadBid gloas)
  -- The envelope passes its checks against that state.
  (verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed).mapError
    .transition
  -- The store keeps the envelope, by the root of its block.
  let payloads := store.payloads.insert root ⟨fork, signed.message⟩
  return { store with payloads := payloads }

end Store

end EthLib.Consensus
