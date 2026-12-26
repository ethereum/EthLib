module

public import EthLib.Base.Json.Document
public import EthLib.Consensus.BeaconApi.ChainEvents
public import EthLib.Consensus.Exports.BeaconApiDebug

/-!
# `Exports.BeaconApiChainEvents`

C-ABI exports of the events that the fork choice of a beacon node sends.

Each export replays the steps of a fork choice case to build its stores.

An event is the name of its topic and the text of its JSON data, as the stream sends them.

A store that cannot be read gives the code of the fork choice error.

A dependent root that cannot be read gives code 0.

An unknown name or fork, an input that does not decode or a bad configuration has code 0.
-/

@[expose] public section

namespace EthLib.Consensus.Exports

open Lean Base
open EthLib.Exports (ExportError Result PyValue pyExport rejectArgument toResult)

/-- An error of the events reaches Python with a code, and a message that names its source.

An error of the fork choice keeps its code, and a dependent root that cannot be read has code 0. -/
instance : ExportError BeaconApi.ChainEventError where
  code
    | .forkChoice e => e.code
    | .dependentRoot _ => 0
  message
    | .forkChoice e => s!"fork choice: {e}"
    | .dependentRoot e => s!"dependent root: {e.message}"

/-- An event of the stream as the name of its topic and the text of its data. -/
def eventRecord (event : BeaconApi.ApiEvent) : String × String :=
  (event.topic.name, Base.Json.toText event.data)

/-- The event records between two stores.

The blocks whose payload is not yet verified are read at the later store. -/
def chainEventRecords {preset : Preset} {fork : Fork} (config : Config)
    (roots : List Root) (genesisRoot : Root) (before after : Store preset fork) :
    Result (List (String × String)) := do
  let events ← toResult none
    (BeaconApi.chainEvents config (optimisticWithBlocks after roots) genesisRoot before after)
  return events.map fun e => eventRecord e.toApiEvent

/-- The events between the store after the first steps of a case and the store after all.

After the arguments of the case comes the number of first steps.

Then come the genesis root, and the roots of the blocks whose payload is not yet verified.

Last come replacements of the configuration. -/
def apiChainEventsOf (args : StoreCaseArgs (Nat × ByteArray × List Root × Option PyValue)) :
    Result (List (String × String)) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, first, genesisRoot, roots,
    replacements) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8
  let config ← configWithValue name replacements
  let checks := if verify then SignatureChecks.bls else SignatureChecks.acceptAll
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  let genesisRoot ← decodeInput Root genesisRoot
  let (before, after, _, _) ←
    replayForkChoiceWithPrefix config checks anchorState anchorBlock steps (some first)
  chainEventRecords config roots genesisRoot before after

/-- The events of the fork choice between two stores of a case.

The first arguments build the store as a fork choice case does.

Next comes the number of first steps that the earlier store takes.

Then come the genesis root, and the roots of the blocks whose payload is not yet verified.

Last come replacements of the configuration, or None. -/
@[export eth_consensus_api_chain_events]
def apiChainEventsExport (args : PyValue) : Result PyValue := pyExport apiChainEventsOf args

/-- The events between each consecutive pair of step counts in one replay.

The counts must increase strictly, and none may exceed the number of steps. -/
def apiChainEventBatchesOf
    (args : StoreCaseArgs (List Nat × ByteArray × List Root × Option PyValue)) :
    Result (List (List (String × String))) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, counts, genesisRoot, roots,
    replacements) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8
  let config ← configWithValue name replacements
  let checks := if verify then SignatureChecks.bls else SignatureChecks.acceptAll
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  let genesisRoot ← decodeInput Root genesisRoot
  -- Keep the last requested store and the records, so earlier stores can be released.
  let initial : List Nat × Option (Store preset fork) × Array (List (String × String)) :=
    (counts, none, #[])
  -- No step after the last count changes a requested store, so the replay stops there.
  let last := counts.getLast?.getD 0
  let ((unmatched, _, batches), _, _, _) ←
      foldForkChoice config checks anchorState anchorBlock (steps.take last) initial
      fun state count current => do
    let (pending, previous, batches) := state
    let next :: rest := pending | return state
    if next != count then return state
    let some before := previous | return (rest, some current, batches)
    let records ← chainEventRecords config roots genesisRoot before current
    return (rest, some current, batches.push records)
  -- The replay visits every count from zero to the last one it reaches once, in that order.
  unless unmatched.isEmpty do
    rejectArgument none "step counts must increase strictly and stay within the replay"
  return batches.toList

/-- One list of Beacon API events per interval, including an empty list for a quiet interval.

The first arguments build the store as a fork choice case does.

Next come the step counts, which must increase strictly and stay at most the number of steps.

Each pair of consecutive counts gives the events between the stores after those steps.

Steps after the last count are not replayed, so their errors are not reported.

Then come the genesis root, and the roots of the blocks whose payload is not yet verified.

Last come replacements of the configuration, or None. -/
@[export eth_consensus_api_chain_event_batches]
def apiChainEventBatchesExport (args : PyValue) : Result PyValue :=
  pyExport apiChainEventBatchesOf args

/-- The event of the last run of the fast confirmation rule in a case that passed.

The slot of the clock is that of the store at that run.

A case with no such run gives code 0. -/
def apiFastConfirmationEventOf (args : StoreCaseArgs (Option PyValue)) :
    Result (String × String) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, replacements) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8
  let config ← configWithValue name replacements
  let checks := if verify then SignatureChecks.bls else SignatureChecks.acceptAll
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  let (_, lastRun, _) ← replayForkChoiceConfirming config checks anchorState anchorBlock steps
  let some (store, fcr) := lastRun
    | rejectArgument none "no run of the fast confirmation rule passed"
  let currentSlot ← toResult "fork choice" (store.getCurrentSlot config)
  let event ← toResult "fork choice" (BeaconApi.fastConfirmationEvent store fcr currentSlot)
  return eventRecord (BeaconApi.ChainEvent.fastConfirmation event).toApiEvent

/-- The event of the last run of the fast confirmation rule in a case that passed.

The first arguments build the store as a fork choice case does.

Then come replacements of the configuration, or None.

The slot of the clock is that of the store at the run.

A case with no run that passed gives code 0. -/
@[export eth_consensus_api_fast_confirmation_event]
def apiFastConfirmationEventExport (args : PyValue) : Result PyValue :=
  pyExport apiFastConfirmationEventOf args

end EthLib.Consensus.Exports
