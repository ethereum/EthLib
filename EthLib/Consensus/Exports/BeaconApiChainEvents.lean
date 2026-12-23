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

The answers that read a store take the checks of signatures as their first argument.

Their C exports sit in the root of the exports that import leanVM, which check leanXMSS from PQ.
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

/-- The events between the store after the first steps of a case and the store after all.

After the arguments of the case comes the number of first steps.

Then come the genesis root, and the roots of the blocks whose payload is not yet verified.

Last come replacements of the configuration. -/
def apiChainEventsOf (checks : SignatureChecks)
    (args : StoreCaseArgs (Nat × ByteArray × List Root × Option PyValue)) :
    Result (List (String × String)) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, first, genesisRoot, roots,
    replacements) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let (config, policy) ← replayConfig name replacements
  let checks := if verify then checks else SignatureChecks.acceptAll
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  let genesisRoot ← decodeInput Root genesisRoot
  let (before, _) ← replayForkChoice policy config checks anchorState anchorBlock (steps.take first)
  let (after, _) ← replayForkChoice policy config checks anchorState anchorBlock steps
  let events ← toResult none
    (BeaconApi.chainEvents config (optimisticWithBlocks (fork := fork) after roots) genesisRoot
      before after)
  return events.map fun e => eventRecord e.toApiEvent

/-- The event of the last run of the fast confirmation rule in a case that passed.

The slot of the clock is that of the store at that run.

A case with no such run gives code 0. -/
def apiFastConfirmationEventOf (checks : SignatureChecks) (args : StoreCaseArgs (Option PyValue)) :
    Result (String × String) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, replacements) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let (config, policy) ← replayConfig name replacements
  let checks := if verify then checks else SignatureChecks.acceptAll
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  let (_, lastRun, _) ←
    replayForkChoiceConfirming policy config checks anchorState anchorBlock steps
  let some (store, fcr) := lastRun
    | rejectArgument none "no run of the fast confirmation rule passed"
  let currentSlot ← toResult "fork choice" (store.getCurrentSlot config)
  let event ← toResult "fork choice" (BeaconApi.fastConfirmationEvent store fcr currentSlot)
  return eventRecord (BeaconApi.ChainEvent.fastConfirmation event).toApiEvent

end EthLib.Consensus.Exports
