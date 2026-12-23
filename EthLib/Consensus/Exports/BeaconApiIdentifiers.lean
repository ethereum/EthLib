module

public import EthLib.Consensus.BeaconApi.Identifiers
public import EthLib.Consensus.Exports.ForkChoice

/-!
# `Exports.BeaconApiIdentifiers`

A C-ABI export that resolves identifiers of the Beacon API against a store of the fork choice.

The store is built as a fork choice case builds it: an anchor state, an anchor block and steps.

A query gives a state or a block identifier as the text of a path.

A validator query gives a validator identifier with the state identifier it is read in.

A text that is no identifier gives its error body as the answer, with code 400.

An answer is tagged, so an error body never reads as a found value.

An identifier that names nothing in the store gives none.

The answers that read a store take the checks of signatures as their first argument.

Their C exports sit in the root of the exports that import leanVM, which check leanXMSS from PQ.
-/

public section

namespace EthLib.Consensus.Exports

open Base Serialization.Ssz
open EthLib.Exports (Result PyValue pyExport ToPy FromPy LawfulPy toPy fromPy)

/-- A query of an identifier, as the text of a path. -/
inductive ApiQuery where
  /-- A state identifier. -/
  | state (text : String)
  /-- A block identifier. -/
  | block (text : String)
  /-- A validator identifier in the state that a state identifier names. -/
  | validator (state validator : String)

derive_py ApiQuery
derive_py_laws ApiQuery

/-- What an identifier names in the store.

A state is given by the block that it follows. -/
structure ApiRead where
  /-- The root of the block, or of the block that the state follows. -/
  root : Root
  /-- The slot of the block, or of the state. -/
  slot : UInt64
  /-- Whether the block is the finalized block or one of its ancestors. -/
  finalized : Bool
  /-- The index of the validator, for a validator query. -/
  index : Option UInt64

derive_py ApiRead
derive_py_laws ApiRead

/-- The answer to a query. -/
inductive ApiAnswer where
  /-- What the query names, or none when the store holds nothing that it names. -/
  | found (read : Option ApiRead)
  /-- The error body of a text that names nothing: its code and its message. -/
  | refused (code : UInt32) (message : String)

derive_py ApiAnswer
derive_py_laws ApiAnswer

/-- The answer that a parse gives, or the error body of a text that names nothing. -/
def withParsed {α : Type} (parsed : Except BeaconApi.ErrorMessage α)
    (answer : α → Option ApiRead) : ApiAnswer :=
  match parsed with
  | .ok id => .found (answer id)
  | .error error => .refused error.code.toUInt32 error.message

/-- What a state identifier names, as a read with no validator, and the state with its fork. -/
def stateRead {preset : Preset} (fork : Fork) (config : Config) (store : Store preset)
    (id : BeaconApi.StateId) : Option (ApiRead × ForkedBeaconState preset) :=
  (BeaconApi.resolveStateId config fork store id).map fun (root, forked) =>
    ({ root
       slot := forked.state.slot
       finalized := BeaconApi.isFinalizedRoot fork store root
       index := none },
      forked)

/-- The answer to a query against a store. -/
def answerQuery {preset : Preset} (fork : Fork) (config : Config) (store : Store preset) :
    ApiQuery → ApiAnswer
  | .state text => withParsed (BeaconApi.parseStateId text) fun id =>
    (stateRead fork config store id).map (·.1)
  | .block text => withParsed (BeaconApi.parseBlockId text) fun id =>
    (BeaconApi.resolveBlockId config fork store id).bind fun root =>
      store.blocks[root]?.map fun block =>
        { root
          slot := block.slot
          finalized := BeaconApi.isFinalizedRoot fork store root
          index := none }
  | .validator stateText validatorText =>
    let ids := do
      return (← BeaconApi.parseStateId stateText, ← BeaconApi.parseValidatorId fork validatorText)
    withParsed ids fun (stateId, validatorId) =>
      -- The validator is found in the state at its own fork.
      (stateRead fork config store stateId).bind fun (read, forked) =>
        (BeaconApi.resolveValidatorId forked.state validatorId).map fun index =>
          { read with index := some index }

/-- The fork choice case that builds a store: the preset, the fork, the anchor and the steps.

The flag says whether the signature checks run. -/
abbrev StoreCase := String × String × ByteArray × ByteArray × List ForkChoiceStep × Bool

/-- The arguments of a fork choice case, then those of a query, in one flat tuple. -/
abbrev StoreCaseArgs (α : Type) :=
  String × String × ByteArray × ByteArray × List ForkChoiceStep × Bool × α

/-- The configuration and the store after the steps of a fork choice case.

The configuration of the preset takes the given replacements, if any.

A case with its own configuration passes it that way.

The given checks of signatures run when the flag of the case asks for them. -/
def storeOfCaseWith (checks : SignatureChecks) (case : StoreCase) (replacements : Option PyValue) :
    Result ((preset : Preset) × Fork × Config × Store preset) := do
  let (name, fork, anchorState, anchorBlock, steps, verify) := case
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let (config, policy) ← replayConfig name replacements
  let checks := if verify then checks else SignatureChecks.acceptAll
  let anchorState ← decodeInput (BeaconState preset fork) anchorState
  let anchorBlock ← decodeInput (BeaconBlock preset fork) anchorBlock
  let (store, _) ← replayForkChoice policy config checks anchorState anchorBlock steps
  return ⟨preset, fork, config, store⟩

/-- The configuration and the store after the steps of a fork choice case, with given checks. -/
def storeOfCase (checks : SignatureChecks) (case : StoreCase) :
    Result ((preset : Preset) × Fork × Config × Store preset) :=
  storeOfCaseWith checks case none

/-- The answer to each query, against the store after the steps of a fork choice case. -/
def apiResolve (checks : SignatureChecks)
    (args : String × String × ByteArray × ByteArray × List ForkChoiceStep × Bool ×
    List ApiQuery) : Result (List ApiAnswer) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, queries) := args
  let ⟨_, fork, config, store⟩ ←
    storeOfCase checks (name, fork, anchorState, anchorBlock, steps, verify)
  return queries.map (answerQuery fork config store)

end EthLib.Consensus.Exports
