module

public import EthLib.Consensus.Exports.Custody
public import EthLib.Consensus.Exports.ForkChoiceValues
public import EthLib.Consensus.Exports.Transition
public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.ForkChoice.ProposerHead
public import EthLib.Consensus.ForkChoice.Sampling
public import EthLib.Cryptography.Exports.Kzg

/-!
# `Exports.ForkChoice`

A C-ABI export that runs a case of the fork choice vectors on one store.

The store starts from an anchor state and an anchor block, given in SSZ.

The steps and the outcome of each step are typed Python values.

A read of the store or a fast confirmation gives a `dict`, and another step gives `None`.

A step that the store rejects gives its error as its outcome, and the run goes on.

An input that the export reads itself, such as bytes that do not decode, has code 0.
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

/-- The little-endian bytes of a number, in a given width. -/
def littleEndian (width value : Nat) : ByteArray :=
  Base.bytesOfVector (ByteOrder.toLE width value)

/-- The leaves of the filtered tree, which the vectors check with their weights.

With no viable node, the pending node of the justified block stands alone. -/
def viableLeaves {preset : Preset} {fork : Fork} (config : Config) (store : Store preset fork) :
    Except ForkChoiceError (List ForkChoiceNode) := do
  let nodes ← store.getFilteredNodeTree config
  if nodes.isEmpty then return [{ root := store.justifiedCheckpoint.root }]
  nodes.filterM fun node => do
    return (← store.getNodeChildren node).all (· ∉ nodes)

/-- What a read of the store gives, with what it asks. -/
def storeRead {preset : Preset} {fork : Fork} (config : Config) (store : Store preset fork)
    (read : ReadRequest) : Except ForkChoiceError StoreRead := do
  let head ← store.getHead config
  let headBlock ← store.block head.root
  let proposerHead ← if read.proposerHead then
      let slot ← store.getCurrentSlot config
      pure (some (← store.getProposerHead config head slot).root)
    else pure none
  let viable ← if read.viable then
      let leaves ← viableLeaves config store
      let tally := store.justifiedTally
      some <$> leaves.mapM fun leaf => do
        return { root := leaf.root
                 weight := ← store.getWeight config tally leaf
                 payloadStatus := leaf.payloadStatus.code }
    else pure none
  let votes ← match read.root with
    | none => pure (none, none)
    | some root =>
      if gloas : .glamsterdam ≤ fork then
        let timeliness ← Store.ptcVotes (store.payloadTimelinessVote gloas) root
        let availability ← Store.ptcVotes (store.payloadDataAvailabilityVote gloas) root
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
def fastConfirmationRead {preset : Preset} {fork : Fork} (store : Store preset fork)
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

Three kinds of step run before this: a PoW block, a payload verdict and the fast confirmation. -/
def runForkChoiceStep {preset : Preset} {fork : Fork} (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (store : Store preset fork) :
    ForkChoiceStep → Result (Except ForkChoiceError (Store preset fork × Option StepRead))
  | .tick seconds => return (·, none) <$> store.onTick config (secondsToMilliseconds seconds)
  | .block input => do
    let signed ← decodeInput (SignedBeaconBlock preset fork) input.block
    return (·, none) <$> store.onBlock config checks sources signed
  | .attestation data => do
    let attestation ← decodeInput (Attestation preset fork) data
    return (·, none) <$> store.onAttestation config checks attestation false
  | .attesterSlashing data => do
    let slashing ← decodeInput (AttesterSlashing preset fork) data
    return (·, none) <$> store.onAttesterSlashing config checks slashing
  | .standaloneAttesterSlashing data => do
    let slashing ← decodeInput (AttesterSlashing preset fork) data
    return do
      -- During the EIP-8560 pause, the handler does not run and the store stays as it was.
      unless (← standaloneSlashingsOpen config store) do return (store, none)
      return (← store.onAttesterSlashing config checks slashing, none)
  | .checks read => return (fun r => (store, some (.store r))) <$> storeRead config store read
  | .executionPayload data | .executionPayloadWithColumns data _ => do
    let signed ← decodeInput (SignedExecutionPayloadEnvelope preset fork) data
    if gloas : .glamsterdam ≤ fork then
      return (·, none) <$> store.onExecutionPayloadEnvelope config checks sources gloas signed
    else rejectArgument none "an envelope needs Gloas or later"
  | .payloadAttestationMessage data => do
    let message ← decodeInput PayloadAttestationMessage data
    if gloas : .glamsterdam ≤ fork then
      return (·, none) <$> store.onPayloadAttestationMessage config checks gloas message false
    else rejectArgument none "a vote of the payload committee needs Gloas or later"
  | .powBlock _ | .payload _ | .fastConfirmation _ =>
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

/-- The part of a replay that can affect a later step. -/
private structure ReplayState (preset : Preset) (fork : Fork) where
  store : Store preset fork
  fcr : FastConfirmationStore
  lastRun : Option (Store preset fork × FastConfirmationStore) := none
  powBlocks : List PowBlock := []
  verdict : Option (Option Hash32) := none

/-- Run one input, keeping the outcomes of any carried operations with that input. -/
private def advanceReplay {preset : Preset} {fork : Fork} (config : Config)
    (checks : SignatureChecks) (adjust : BlockSources preset fork → BlockSources preset fork)
    (setup : Cryptography.Kzg.TrustedSetup) (state : ReplayState preset fork)
    (step : ForkChoiceStep) : Result (ReplayState preset fork × List StepOutcome) := do
    let mut store := state.store
    let mut verdict := state.verdict
    match step with
    | .powBlock data =>
      let block ← decodeInput PowBlock data
      return ({ state with powBlocks := block :: state.powBlocks }, [.ok none])
    | .payload ⟨status, latestValidHash⟩ =>
      let next := if status ∈ invalidStatuses then some latestValidHash else none
      return ({ state with verdict := next }, [.ok none])
    | .fastConfirmation () =>
      match do
          -- The fast confirmation vectors give no payload an optimistic status.
          --
          -- So no block of the store is optimistic.
          let optimistic : OptimisticStore preset fork :=
            { optimisticRoots := [], head := default, blocks := store.blocks }
          let next ← store.onFastConfirmation config optimistic state.fcr
          return (next, ← fastConfirmationRead store next) with
      | .ok (next, read) =>
        return ({ state with fcr := next, lastRun := some (store, next) },
          [.ok (some (.fastConfirmation read))])
      | .error e => return (state, [toResult none (.error e)])
    | _ => pure ()
    -- Only this step can use the blobs or columns that come with it.
    let (held, returned) ← match step with
      | .block (.withBlobs _ blobs proofs) => do
        let held ← heldBlobs blobs proofs
        pure (held, some #[])
      | .block (.withColumns _ []) | .executionPayloadWithColumns _ [] => pure ((#[], #[]), none)
      | .block (.withColumns _ columns) | .executionPayloadWithColumns _ columns => do
        let columns ← columns.toArray.mapM (decodeInput (DataColumnSidecar preset fork))
        pure ((#[], #[]), some columns)
      | _ => pure ((#[], #[]), some #[])
    let known := state.powBlocks
    -- A verdict judges the next payload: in a block before Gloas, in an envelope from Gloas.
    let judged : Bool := match step with
      | .block _ => fork < .glamsterdam
      | .executionPayload _ | .executionPayloadWithColumns _ _ => .glamsterdam ≤ fork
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
    let mut outcome ← runForkChoiceStep config checks (adjust sources) store step
    -- The operations of a block run only once the store admits it, before any verdict on it.
    let mut carried : Array StepOutcome := #[]
    if let (.block input, .ok (admitted, read)) := (step, outcome) then
      let signed ← decodeInput (SignedBeaconBlock preset fork) input.block
      let mut next := admitted
      for attestation in signed.message.body.attestations.data do
        match next.onAttestation config checks attestation true with
        | .ok voted =>
          next := voted
          carried := carried.push (.ok none)
        | .error e => carried := carried.push (toResult none (.error e))
      for slashing in signed.message.body.attesterSlashings.data do
        match next.onAttesterSlashing config checks slashing with
        | .ok slashed =>
          next := slashed
          carried := carried.push (.ok none)
        | .error e => carried := carried.push (toResult none (.error e))
      outcome := .ok (next, read)
    -- A verdict can invalidate earlier payloads even when this step fails.
    if let some latestValidHash := invalid then
      let after := match outcome with
        | .ok (next, _) => next
        | .error _ => store
      -- A verdict on an envelope reaches a known block only if it carries the payload of its bid.
      let judgedBlock ← match step with
        | .block input => do
          pure (some (← decodeInput (SignedBeaconBlock preset fork) input.block).message)
        | .executionPayload data | .executionPayloadWithColumns data _ => do
          let signed ← decodeInput (SignedExecutionPayloadEnvelope preset fork) data
          if gloas : .glamsterdam ≤ fork then
            -- At import a null hash rejects only this envelope, since the fault may lie in its bid.
            --
            -- EthLib reads a repeated import the same way.
            let answer := PayloadAnswer.status PAYLOAD_STATUS_INVALIDATED latestValidHash
            let .invalidate _ := importAction answer | pure none
            pure (after.blocks[signed.message.beaconBlockRoot]?.filter fun block =>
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
    | .ok (next, read) => return ({ state with store := next, verdict }, .ok read :: carried.toList)
    | .error e => return ({ state with store, verdict }, [toResult none (.error e)])

/-- Read the store at each step count, including the count after the last input. -/
private def replayFrom {α : Type} {preset : Preset} {fork : Fork}
    (advance : ReplayState preset fork → ForkChoiceStep →
      Result (ReplayState preset fork × List StepOutcome))
    (readStore : α → Nat → Store preset fork → Result α)
    (state : ReplayState preset fork) (init : α) (outcomes : Array (List StepOutcome))
    (steps : List ForkChoiceStep) : Result (α × Store preset fork ×
      Option (Store preset fork × FastConfirmationStore) × List (List StepOutcome)) := do
  let readings ← readStore init outcomes.size state.store
  match steps with
  | [] => return (readings, state.store, state.lastRun, outcomes.toList)
  | step :: rest =>
    let (next, results) ← advance state step
    -- Each input adds one list, even when an admitted block carries several operations.
    replayFrom advance readStore next readings (outcomes.push results) rest

/-- Replay a fork choice case and read the store after each number of completed steps.

The first read sees the anchor at count zero.

The last read sees the final store.

Each read takes the result of the preceding read, starting from the initial value.

It also gives the final store and the outcomes of each step.

An admitted block gives its admission outcome, then the outcomes of its attestations and slashings.

Each of these handlers commits independently, so a rejected one undoes no earlier one.

A rejected block gives only its error, and its attestations and slashings do not run.

An invalid verdict can remove blocks or payloads even after a rejected step.

For an admitted block, that removal follows its attestations and slashings.

If that removal fails, the step gives only the error and leaves the store as it was.

A null latest valid hash at envelope import rejects only that envelope.

Other steps give one outcome.

It also gives the store at the last run of the fast confirmation rule that passed, if any.

With it comes the fast confirmation store after that run.

The store starts from an anchor state and an anchor block.

The caller may change the sources that each step reads.

The change to the sources does not change which blocks an invalid verdict removes.

A verdict judges the payload of the next block before Gloas.

From Gloas it judges the payload of the next envelope. -/
def foldForkChoice {α : Type} {preset : Preset} {fork : Fork} (config : Config)
    (checks : SignatureChecks) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (steps : List ForkChoiceStep)
    (init : α) (readStore : α → Nat → Store preset fork → Result α)
    (adjust : BlockSources preset fork → BlockSources preset fork := id) :
    Result (α × Store preset fork ×
      Option (Store preset fork × FastConfirmationStore) × List (List StepOutcome)) := do
  let store ← toResult "fork choice" (getForkchoiceStore config anchorState anchorBlock)
  let setup ← toResult none ((Cryptography.Kzg.Exports.embeddedSetup ()).mapError fun e =>
    UnreadArgument.mk e.message)
  replayFrom (advanceReplay config checks adjust setup) readStore
    { store, fcr := getFastConfirmationStore store } init #[] steps

/-- Replay a fork choice case, keeping the store after a requested number of steps.

It also gives the final store and the outcomes of each step.

Without a count, or with a count at least the number of steps, the kept store is the final store. -/
def replayForkChoiceWithPrefix {preset : Preset} {fork : Fork} (config : Config)
    (checks : SignatureChecks) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (steps : List ForkChoiceStep)
    (first : Option Nat)
    (adjust : BlockSources preset fork → BlockSources preset fork := id) :
    Result (Store preset fork × Store preset fork ×
      Option (Store preset fork × FastConfirmationStore) × List (List StepOutcome)) := do
  let keep (earlier : Option (Store preset fork)) (count : Nat) (current : Store preset fork) :
      Result (Option (Store preset fork)) :=
    pure (if first == some count then some current else earlier)
  let (earlier, store, lastRun, outcomes) ←
    foldForkChoice config checks anchorState anchorBlock steps none keep adjust
  return (earlier.getD store, store, lastRun, outcomes)

/-- The final store, the last successful fast confirmation and the outcomes of each step.

It replays as the function above does, without keeping an earlier store. -/
def replayForkChoiceConfirming {preset : Preset} {fork : Fork} (config : Config)
    (checks : SignatureChecks) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (steps : List ForkChoiceStep)
    (adjust : BlockSources preset fork → BlockSources preset fork := id) :
    Result (Store preset fork × Option (Store preset fork × FastConfirmationStore) ×
      List (List StepOutcome)) := do
  let (_, store, lastRun, outcomes) ←
    replayForkChoiceWithPrefix config checks anchorState anchorBlock steps none adjust
  return (store, lastRun, outcomes)

/-- The store after the steps of a fork choice case, and the handler outcomes of each step. -/
def replayForkChoice {preset : Preset} {fork : Fork} (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork)
    (steps : List ForkChoiceStep)
    (adjust : BlockSources preset fork → BlockSources preset fork := id) :
    Result (Store preset fork × List (List StepOutcome)) := do
  let (store, _, outcomes) ←
    replayForkChoiceConfirming config checks anchorState anchorBlock steps adjust
  return (store, outcomes)

/-- The arguments of a fork choice replay, from the preset name to the configuration changes. -/
abbrev ForkChoiceArgs :=
  String × String × ByteArray × ByteArray × List ForkChoiceStep × Bool × Option PyValue

/-- Replay a fork choice case, optionally adding the sampling columns of a node. -/
private def replayForNode (args : ForkChoiceArgs)
    (node : Option (DataAvailability.NodeID × UInt64)) :
    Result (List (List StepOutcome)) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, replacements) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8
  let config ← configWithValue name replacements
  let checks := if verify then SignatureChecks.bls else SignatureChecks.acceptAll
  let adjust ← match node with
    | none => pure id
    | some (nodeId, count) => do
      unless .fusaka ≤ fork do rejectArgument none "sampling needs Fulu or later"
      -- An invalid selection is an error of the call, before any step can fail.
      toResult none ((BlockSources.withSampling (fork := fork) config preset nodeId count
        custodyFuel).mapError fun e => UnreadArgument.mk (custodyErrorText e))
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  return (← replayForkChoice config checks anchorState anchorBlock steps adjust).2

/-- The handler outcomes of each step of a fork choice case, from an anchor state and block.

A step that the store rejects gives the error as its outcome, and the run goes on. -/
def forkChoice (args : ForkChoiceArgs) : Result (List (List StepOutcome)) :=
  replayForNode args none

/-- Check the sampling columns of a node as well as each column a step supplies. -/
def forkChoiceWithSampling (args : DataAvailability.NodeID × UInt64 × ForkChoiceArgs) :
    Result (List (List StepOutcome)) :=
  let (nodeId, count, rest) := args
  replayForNode rest (some (nodeId, count))

/-- Replay fork choice with the sampling columns of a node at Fulu or Gloas.

A Fulu block step, or a Gloas `execution_payload_with_columns` step, supplies the columns.

The node ID and custody group count precede the usual arguments of the replay.

A fork before Fulu, or a failed selection, fails the call with code 0. -/
@[export eth_consensus_fork_choice_with_sampling]
def forkChoiceWithSamplingExport (args : PyValue) : Result PyValue :=
  pyExport forkChoiceWithSampling args

/-- The handler outcomes of each step of a fork choice case, from an anchor state and block.

Each input gives a nonempty list of outcomes.

An admitted block gives its admission, then its attestations and slashings.

A rejected block gives only its error.

A rejected handler changes nothing itself, and later handlers still run.

An invalid verdict can remove blocks or payloads even after a rejected step.

A null latest valid hash at envelope import rejects only that envelope.

The arguments are the preset, the fork, the anchor state and the anchor block in SSZ, and the steps.

Then come whether the signature checks run, and replacements of values of the configuration. -/
@[export eth_consensus_fork_choice]
def forkChoiceExport (args : PyValue) : Result PyValue := pyExport forkChoice args

end EthLib.Consensus.Exports
