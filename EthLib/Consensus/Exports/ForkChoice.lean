module

public import EthLib.Consensus.Exports.Custody
public import EthLib.Consensus.Exports.ForkChoiceValues
public import EthLib.Consensus.Exports.Transition
public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.ForkChoice.ProposerHead
public import EthLib.Consensus.ForkChoice.Sampling
public import EthLib.Consensus.ForkChoice.SlashingPause
public import EthLib.Cryptography.Exports.Kzg

/-!
# `Exports.ForkChoice`

A C-ABI export that runs a case of the fork choice vectors on one store.

The store starts from an anchor state and an anchor block, given in SSZ.

The steps and the outcome of each step are typed Python values.

A read of the store or a fast confirmation gives a `dict`, and another step gives `None`.

A step that the store rejects gives its error as its outcome, and the run goes on.

An input that the export reads itself, such as bytes that do not decode, has code 0.

The C export sits in `Exports.LeanVM`, which passes the signature checks.
-/

public section

namespace EthLib.Consensus.Exports

open Base Serialization.Ssz
open EthLib.Exports (ExportError Result PyValue UnreadArgument pyExport rejectArgument
  toResult)

/-- An error of the fork choice reaches Python with its code and its printed form. -/
instance : ExportError ForkChoiceError where
  code := ForkChoiceError.code
  message := toString

/-- Read the replay policy separately from the pinned schedule, which has no Izar epoch.

With neither setting, defer the missing epoch error until the pause can affect an operation. -/
def replayConfig (name : String) (replacements : Option PyValue) :
    Result (Config × Option SlashingPause) := do
  let config ← configWithValue name replacements
  let some (.dict entries) := replacements | return (config, none)
  let epoch := entries.find? (·.1 == "IZAR_FORK_EPOCH")
  let switch := entries.find? (·.1 == "ENFORCE_EIP_8560")
  let enabled ← match switch with
    | none => pure true
    | some (_, value) =>
      toResult "ENFORCE_EIP_8560"
        ((EthLib.Exports.fromPy (α := Bool) value).mapError UnreadArgument.mk)
  let some (_, value) := epoch | do
    if switch.isNone then return (config, none)
    if enabled then
      rejectArgument none "ENFORCE_EIP_8560 requires IZAR_FORK_EPOCH"
    return (config, some .disabled)
  let izar ← toResult "IZAR_FORK_EPOCH"
    ((EthLib.Exports.fromPy (α := Epoch) value).mapError UnreadArgument.mk)
  return (config, some (.configure izar enabled))

/-- A block needs the end epoch only if it carries a slashing at or after Gloas. -/
def replayBlockPolicy {preset : Preset} {fork : Fork} (policy : Option SlashingPause)
    (config : Config) (block : BeaconBlock preset fork) : Result SlashingPause := do
  if let some configured := policy then return configured
  if block.body.attesterSlashings.data.isEmpty ||
      computeEpochAtSlot preset block.slot < config.GLOAS_FORK_EPOCH then
    return .disabled
  rejectArgument none "ENFORCE_EIP_8560 requires IZAR_FORK_EPOCH"

/-- Standalone evidence needs the end epoch once the store reaches Gloas. -/
def replayStandalonePolicy {preset : Preset} (policy : Option SlashingPause) (config : Config)
    (store : Store preset) : Result SlashingPause := do
  if let some configured := policy then return configured
  let epoch ← toResult "fork choice" (store.getCurrentStoreEpoch config)
  if epoch < config.GLOAS_FORK_EPOCH then return .disabled
  rejectArgument none "ENFORCE_EIP_8560 requires IZAR_FORK_EPOCH"

/-- The little-endian bytes of a number, in a given width. -/
def littleEndian (width value : Nat) : ByteArray :=
  Base.bytesOfVector (ByteOrder.toLE width value)

/-- The leaves of the filtered tree, which the vectors check with their weights.

With no viable node, the pending node of the justified block stands alone. -/
def viableLeaves {preset : Preset} (fork : Fork) (config : Config) (store : Store preset) :
    Except ForkChoiceError (List ForkChoiceNode) := do
  let nodes ← store.getFilteredNodeTree config fork
  if nodes.isEmpty then return [{ root := store.justifiedCheckpoint.root }]
  nodes.filterM fun node => do
    return (← store.getNodeChildren fork node).all (· ∉ nodes)

/-- What a read of the store gives, with what it asks. -/
def storeRead {preset : Preset} (fork : Fork) (config : Config) (store : Store preset)
    (read : ReadRequest) : Except ForkChoiceError StoreRead := do
  let head ← store.getHead config fork
  let headBlock ← store.block head.root
  let proposerHead ← if read.proposerHead then
      let slot ← store.getCurrentSlot config
      pure (some (← store.getProposerHead config fork head slot).root)
    else pure none
  let viable ← if read.viable then
      let leaves ← viableLeaves fork config store
      let tally := store.justifiedTally fork
      some <$> leaves.mapM fun leaf => do
        return { root := leaf.root
                 weight := ← store.getWeight config fork tally leaf
                 payloadStatus := leaf.payloadStatus.code }
    else pure none
  let votes ← match read.root with
    | none => pure (none, none)
    | some root =>
      if .glamsterdam ≤ fork then
        let timeliness ← Store.ptcVotes store.payloadTimelinessVote root
        let availability ← Store.ptcVotes store.payloadDataAvailabilityVote root
        pure (some timeliness.toList, some availability.toList)
      else throw (.forkNotYetSpecified fork)
  return {
    head := { slot := headBlock.slot, root := head.root, payloadStatus := head.payloadStatus.code }
    timeMs := store.timeMs
    genesisTimeMs := store.genesisTimeMs
    justifiedCheckpoint := .of store.justifiedCheckpoint
    finalizedCheckpoint := .of store.finalizedCheckpoint
    proposerBoostRoot := store.proposerBoostRoot
    proposerHead
    viableForHeadRootsAndWeights := viable
    payloadTimelinessVote := votes.1
    payloadDataAvailabilityVote := votes.2 }

/-- What the fast confirmation of a slot gives, from Bellatrix with the safe execution block. -/
def fastConfirmationRead {preset : Preset} (fork : Fork) (store : Store preset)
    (fcr : FastConfirmationStore) : Except ForkChoiceError FastConfirmationRead := do
  let safe ← if bellatrix : .bellatrix ≤ fork then
      some <$> store.getSafeExecutionBlockHash fcr bellatrix
    else pure none
  return {
    previousEpochObservedJustifiedCheckpoint := .of fcr.previousEpochObservedJustifiedCheckpoint
    currentEpochObservedJustifiedCheckpoint := .of fcr.currentEpochObservedJustifiedCheckpoint
    previousEpochGreatestUnrealizedCheckpoint := .of fcr.previousEpochGreatestUnrealizedCheckpoint
    previousSlotHead := fcr.previousSlotHead
    currentSlotHead := fcr.currentSlotHead
    confirmedRoot := fcr.confirmedRoot
    safeExecutionBlockHash := safe }

/-- The outcome of a step: what it reads, or the code and the message of the error that rejects it.

The message carries no prefix, unlike an error of the whole call. -/
abbrev StepOutcome := Except (UInt32 × String) (Option StepRead)

/-- The store after a step and what the step reads, or the error that rejects it.

Blocks run separately because they also give the outcome of each carried operation. -/
def runForkChoiceStep {preset : Preset} {fork : Fork} (policy : Option SlashingPause)
    (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (store : Store preset) :
    ForkChoiceStep → Result (Except ForkChoiceError (Store preset × Option StepRead))
  | .tick seconds => return (·, none) <$> store.onTick config (secondsToMilliseconds seconds)
  | .attestation data => do
    let attestation ← decodeInput (Attestation preset fork) data
    return (·, none) <$> store.onAttestation config checks attestation .wire
  | .attesterSlashing data => do
    let slashing ← decodeInput (AttesterSlashing preset fork) data
    let policy ← replayStandalonePolicy policy config store
    return (·, none) <$> policy.onStandalone config checks store slashing
  | .checks read => return (fun r => (store, some (.store r))) <$> storeRead fork config store read
  | .executionPayload data => do
    let signed ← decodeInput (SignedExecutionPayloadEnvelope preset fork) data
    if gloas : .glamsterdam ≤ fork then
      return (·, none) <$> store.onExecutionPayloadEnvelope config checks sources gloas signed
    else rejectArgument none "an envelope needs Gloas or later"
  | .payloadAttestationMessage data => do
    let message ← decodeInput (PayloadAttestationMessage fork) data
    if gloas : .glamsterdam ≤ fork then
      return (·, none) <$> store.onPayloadAttestationMessage config checks gloas message false
    else rejectArgument none "a vote of the payload committee needs Gloas or later"
  | .block _ | .powBlock _ | .payload _ | .fastConfirmation _ =>
    rejectArgument none "this step does not run on the store alone"

/-- The blobs and the proofs that the node holds for a block. -/
def heldBlobs (blobs proofs : List ByteArray) :
    Result (Array Cryptography.Kzg.Blob × Array Cryptography.Kzg.KZGProof) := do
  let blobs ← blobs.toArray.mapM (decodeInput Cryptography.Kzg.Blob)
  let proofs ← proofs.toArray.mapM (decodeInput Cryptography.Kzg.KZGProof)
  return (blobs, proofs)

/-- The verdicts of the execution layer that find a payload invalid, by their Engine API names.

The `status` field of [the payload status of the Engine API][status] lists both names.

[status]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payloadstatusv1 -/
def invalidStatuses : List String := ["INVALID", "INVALID_BLOCK_HASH"]

/-- The store after the steps of a fork choice case, and the handler outcomes of each step.

An admitted block gives its admission outcome, then the outcomes of its attestations and slashings.

Each of these handlers commits independently, so a rejected one undoes no earlier one.

A rejected block gives only its error, and its attestations and slashings do not run.

An invalid verdict applies its removal after the step, whether the step is admitted or not.

For an admitted block, that removal follows its attestations and slashings.

If that removal fails, the step gives only the error and leaves the store as it was.

Other steps give one outcome.

It also gives the store at the last run of the fast confirmation rule that passed, if any.

With it comes the fast confirmation store after that run.

The store starts from an anchor state and an anchor block.

The caller may change the sources that each step reads.

The change to the sources does not change which blocks an invalid verdict removes.

A verdict judges the payload of the next block before Gloas.

From Gloas it judges the payload of the next envelope. -/
def replayForkChoiceConfirming {preset : Preset} {fork : Fork} (policy : Option SlashingPause)
    (config : Config) (checks : SignatureChecks) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (steps : List ForkChoiceStep)
    (adjust : BlockSources preset fork → BlockSources preset fork := id) :
    Result (Store preset × Option (Store preset × FastConfirmationStore) ×
      List (List StepOutcome)) := do
  let mut store ← toResult "fork choice" (getForkchoiceStore config anchorState anchorBlock)
  let mut fcr := getFastConfirmationStore store
  let mut lastRun : Option (Store preset × FastConfirmationStore) := none
  let mut outcomes : Array (List StepOutcome) := #[]
  let mut powBlocks : List PowBlock := []
  let mut verdict : Option (Option Hash32) := none
  let setup ← toResult none ((Cryptography.Kzg.Exports.embeddedSetup ()).mapError fun e =>
    UnreadArgument.mk e.message)
  for step in steps do
    match step with
    | .powBlock data =>
      powBlocks := (← decodeInput PowBlock data) :: powBlocks
      outcomes := outcomes.push [.ok none]
      continue
    | .payload ⟨status, latestValidHash⟩ =>
      verdict := if status ∈ invalidStatuses then some latestValidHash else none
      outcomes := outcomes.push [.ok none]
      continue
    | .fastConfirmation () =>
      match do
          -- The fast confirmation vectors give no payload an optimistic status.
          --
          -- So no block of the store is optimistic.
          --
          -- The optimistic store holds the blocks of the fork of the case.
          let optimistic : OptimisticStore preset fork :=
            { optimisticRoots := [], head := default,
              blocks :=
                store.blocks.filterMap fun _ (block : ForkedBeaconBlock preset) => block.get? fork }
          let next ← store.onFastConfirmation config optimistic fcr
          return (next, ← fastConfirmationRead fork store next) with
      | .ok (next, read) =>
        fcr := next
        lastRun := some (store, next)
        outcomes := outcomes.push [.ok (some (.fastConfirmation read))]
      | .error e => outcomes := outcomes.push [toResult none (.error e)]
      continue
    | _ => pure ()
    -- The blobs, the columns and the verdict of a block serve only that block.
    let (held, returned) ← match step with
      | .block (.withBlobs _ blobs proofs) => do
        let held ← heldBlobs blobs proofs
        pure (held, some #[])
      | .block (.withColumns _ []) => pure ((#[], #[]), none)
      | .block (.withColumns _ columns) => do
        let columns ← columns.toArray.mapM (decodeInput (DataColumnSidecar preset fork))
        pure ((#[], #[]), some columns)
      | _ => pure ((#[], #[]), some #[])
    let known := powBlocks
    -- A verdict judges the next payload: in a block before Gloas, in an envelope from Gloas.
    let judged : Bool := match step with
      | .block _ => fork < .glamsterdam
      | .executionPayload _ => .glamsterdam ≤ fork
      | _ => false
    let invalid := if judged then verdict else none
    if judged then verdict := none
    let sources : BlockSources preset fork := {
      engine := .constant invalid.isNone
      powBlock := fun hash => known.find? (·.blockHash = hash)
      blobsAndProofs := fun _ => some held
      columns := fun _ => returned
      -- The vectors give the columns that the node samples, so it samples exactly their indices.
      --
      -- The check of the sampled columns then passes or fails as the check of each column does.
      sampled := fun _ => returned.elim [] fun sidecars => sidecars.toList.map (·.index)
      setup }
    -- Admission precedes all carried operations, which in turn precede the payload verdict.
    let (result, carried) ← match step with
      | .block input => do
        let signed ← decodeInput (SignedBeaconBlock preset fork) input.block
        let policy ← replayBlockPolicy policy config signed.message
        let (outcome, operations) :=
          policy.importBlock config checks (adjust sources) store signed
        let carried := operations.toList.map fun op => toResult none (op.map fun _ => none)
        pure ((·, none) <$> outcome, carried)
      | _ => do
        let outcome ← runForkChoiceStep policy config checks (adjust sources) store step
        pure (outcome, [])
    let mut outcome := result
    -- An invalid verdict removes blocks, whether the step itself fails or not.
    if let some latestValidHash := invalid then
      let after := match outcome with
        | .ok (next, _) => next
        | .error _ => store
      -- A verdict on an envelope reaches a known block only if it carries the payload of its bid.
      let judgedBlock ← match step with
        | .block input => do
          pure (some (← decodeInput (SignedBeaconBlock preset fork) input.block).message)
        | .executionPayload data => do
          let signed ← decodeInput (SignedExecutionPayloadEnvelope preset fork) data
          if gloas : .glamsterdam ≤ fork then
            -- The stored block at the fork of the envelope.
            let stored := after.blocks[signed.message.beaconBlockRoot]?.bind (·.get? fork)
            pure (stored.filter fun block =>
              (block.body.signedExecutionPayloadBid gloas).message.blockHash ==
                signed.message.payload.blockHash)
          else pure none
        | _ => pure none
      if let some block := judgedBlock then
        match after.onInvalidPayload block latestValidHash with
        | .ok removed =>
          store := removed
          outcome := outcome.map fun (_, read) => (removed, read)
        | .error e => outcome := .error e
    match outcome with
    | .ok (next, read) =>
      store := next
      outcomes := outcomes.push (.ok read :: carried)
    | .error e => outcomes := outcomes.push [toResult none (.error e)]
  return (store, lastRun, outcomes.toList)

/-- The store after the steps of a fork choice case, and the handler outcomes of each step. -/
def replayForkChoice {preset : Preset} {fork : Fork} (policy : Option SlashingPause)
    (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork)
    (steps : List ForkChoiceStep)
    (adjust : BlockSources preset fork → BlockSources preset fork := id) :
    Result (Store preset × List (List StepOutcome)) := do
  let (store, _, outcomes) ←
    replayForkChoiceConfirming policy config checks anchorState anchorBlock steps adjust
  return (store, outcomes)

/-- The arguments of a fork choice replay, from the preset name to the configuration changes. -/
abbrev ForkChoiceArgs :=
  String × String × ByteArray × ByteArray × List ForkChoiceStep × Bool × Option PyValue

/-- Replay a fork choice case under some checks, with the sampling columns of a node if given. -/
private def replayForNode (checks : SignatureChecks) (args : ForkChoiceArgs)
    (node : Option (DataAvailability.NodeID × UInt64)) :
    Result (List (List StepOutcome)) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, replacements) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let (config, policy) ← replayConfig name replacements
  let checks := if verify then checks else SignatureChecks.acceptAll
  let adjust ← match node with
    | none => pure id
    | some (nodeId, count) => do
      -- The replay can supply columns with a block, but not with a payload envelope.
      unless fork = .fusaka do rejectArgument none "sampling in block replay needs Fulu"
      -- An invalid selection is an error of the call, before any step can fail.
      toResult none ((BlockSources.withSampling (fork := fork) config preset nodeId count
        custodyFuel).mapError fun e => UnreadArgument.mk (custodyErrorText e))
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  return (← replayForkChoice policy config checks anchorState anchorBlock steps adjust).2

/-- The handler outcomes of each step of a fork choice case, from an anchor state and block.

A step that the store rejects gives the error as its outcome, and the run goes on. -/
def forkChoice (checks : SignatureChecks) (args : ForkChoiceArgs) :
    Result (List (List StepOutcome)) :=
  replayForNode checks args none

/-- At Fulu, check the sampling columns of a node as well as each column a step supplies. -/
def forkChoiceWithSampling (args : DataAvailability.NodeID × UInt64 × ForkChoiceArgs) :
    Result (List (List StepOutcome)) :=
  let (nodeId, count, rest) := args
  -- Fulu signs with BLS only.
  replayForNode SignatureChecks.bls rest (some (nodeId, count))

/-- The handler outcomes of a Fulu fork choice case with the sampling columns of a node.

The node ID and custody group count precede the usual arguments of the replay.

A fork other than Fulu, or a failed selection, fails the call with code 0. -/
@[export eth_consensus_fork_choice_with_sampling]
def forkChoiceWithSamplingExport (args : PyValue) : Result PyValue :=
  pyExport forkChoiceWithSampling args

end EthLib.Consensus.Exports
