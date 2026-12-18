module

public import EthLib.Consensus.Exports.BeaconApiIdentifiers
public import EthLib.Consensus.ReqResp.Handshake

/-!
# `Exports.Handshake`

The verdict of the status handshake on the store of a fork choice case, for a C-ABI export.

The verdict takes the checks of signatures as its first argument.

Its C export sits in the root of the exports that import leanVM, which check leanXMSS from PQ.
-/

public section

namespace EthLib.Consensus.Exports

open Lean Base
open EthLib.Exports (Result PyValue pyExport toResult)

/-- The status of a peer from its fields: the fork digest, the finalized checkpoint, the head. -/
abbrev StatusArgs := ForkDigest × Root × Epoch × Root × Slot

/-- The verdict on the status of a peer, against the store after the steps of a fork choice case.

The verdict is `keep`, `other_fork`, or `other_finalized` with the root of the local block.

The given checks of signatures run when the flag of the case asks for them. -/
def statusVerdictOf (checks : SignatureChecks)
    (args : StoreCaseArgs (Option PyValue × ForkDigest × StatusArgs)) :
    Result (String × Option Root) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, replacements, localDigest,
    forkDigest, finalizedRoot, finalizedEpoch, headRoot, headSlot) := args
  let ⟨_, storeFork, _, store⟩ ←
    storeOfCaseWith checks (name, fork, anchorState, anchorBlock, steps, verify) replacements
  -- The verdict does not read the field that Fulu adds, so a status of Phase 0 carries the peer's.
  let peer : Status .phase0 :=
    { forkDigest, finalizedRoot, finalizedEpoch, headRoot, headSlot,
      earliestAvailableSlot := fun h => absurd h (by decide) }
  return match ← toResult none (statusVerdict storeFork localDigest store peer) with
    | .keep => ("keep", none)
    | .otherFork => ("other_fork", none)
    | .otherFinalized root => ("other_finalized", some root)

end EthLib.Consensus.Exports
