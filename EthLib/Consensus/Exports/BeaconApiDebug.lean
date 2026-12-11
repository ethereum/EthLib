module

public import EthLib.Consensus.BeaconApi.Debug
public import EthLib.Consensus.Exports.BeaconApiValidatorData

/-!
# `Exports.BeaconApiDebug`

C-ABI exports of the answers of the Beacon API that show the tree of the fork choice.

Each takes the store after the steps of a fork choice case.

The roots of the blocks whose payload is not yet verified are given as a list.

The configuration of the preset may take replacements, as a case with its own configuration does.

A store whose tree cannot be read gives the error with code 500.

An unknown name or fork, or an input that does not decode, has code 0.

The answers that read a store take the checks of signatures as their first argument.

Their C exports sit in the root of the exports that import leanVM, which check leanXMSS from PQ.
-/

@[expose] public section

namespace EthLib.Consensus.Exports

open Lean Base
open EthLib.Exports (Result PyValue pyExport toResult)

/-- An optimistic store with the blocks of a store and the roots not yet verified. -/
def optimisticWithBlocks {preset : Preset} {fork : Fork} (store : Store preset)
    (roots : List Root) : OptimisticStore preset fork :=
  optimisticOf roots store.blocks

/-- The JSON response of the fork choice endpoint. -/
def apiForkChoiceOf (checks : SignatureChecks)
    (args : StoreCaseArgs (List Root × Option PyValue)) : Result PyValue := do
  let (name, fork, anchorState, anchorBlock, steps, verify, roots, replacements) := args
  let ⟨_, fork, config, store⟩ ←
    storeOfCaseWith checks (name, fork, anchorState, anchorBlock, steps, verify) replacements
  let envelope ← toResult none
    (BeaconApi.forkChoiceResponse config store (optimisticWithBlocks (fork := fork) store roots))
  return PyValue.ofJson envelope.toJson

/-- The JSON response of the heads endpoint. -/
def apiChainHeadsOf (checks : SignatureChecks)
    (args : StoreCaseArgs (List Root × Option PyValue)) : Result PyValue := do
  let (name, fork, anchorState, anchorBlock, steps, verify, roots, replacements) := args
  let ⟨_, fork, config, store⟩ ←
    storeOfCaseWith checks (name, fork, anchorState, anchorBlock, steps, verify) replacements
  let envelope ← toResult none
    (BeaconApi.chainHeadsResponse config store (optimisticWithBlocks (fork := fork) store roots))
  return PyValue.ofJson envelope.toJson

end EthLib.Consensus.Exports
