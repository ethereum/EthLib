module

public import EthLib.Consensus.Exports.BeaconApiIdentifiers
public import EthLib.Consensus.ReqResp.Handshake

/-!
# `Exports.Handshake`

C-ABI exports for the verdict of the status handshake, callable from the Python C extension.
-/

public section

namespace EthLib.Consensus.Exports

open Lean Base
open EthLib.Exports (Result PyValue pyExport toResult)

/-- The status of a peer from its fields: the fork digest, the finalized checkpoint, the head. -/
abbrev StatusArgs := ForkDigest × Root × Epoch × Root × Slot

/-- The verdict on the status of a peer, against the store after the steps of a fork choice case.

The verdict is `keep`, `other_fork`, or `other_finalized` with the root of the local block. -/
def statusVerdictOf (args : StoreCaseArgs (Option PyValue × ForkDigest × StatusArgs)) :
    Result (String × Option Root) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, replacements, localDigest,
    forkDigest, finalizedRoot, finalizedEpoch, headRoot, headSlot) := args
  let ⟨_, _, _, store⟩ ←
    storeOfCaseWith (name, fork, anchorState, anchorBlock, steps, verify) replacements
  -- The verdict does not read the field that Fulu adds, so a status of Phase 0 carries the peer's.
  let peer : Status .phase0 :=
    { forkDigest, finalizedRoot, finalizedEpoch, headRoot, headSlot,
      earliestAvailableSlot := fun h => absurd h (by decide) }
  return match ← toResult none (statusVerdict localDigest store peer) with
    | .keep => ("keep", none)
    | .otherFork => ("other_fork", none)
    | .otherFinalized root => ("other_finalized", some root)

/-- The verdict on the status of a peer, against the store after the steps of a fork choice case.

The first arguments build the store as a fork choice case does.

Then come replacements of the configuration or None, the local fork digest, and the status.

The status of the peer is its five fields, in the order of the container.

An argument of the wrong shape has code 0. -/
@[export eth_consensus_status_verdict]
def statusVerdictExport (args : PyValue) : Result PyValue := pyExport statusVerdictOf args

end EthLib.Consensus.Exports
