module

public import Init

/-!
# `Consensus.BeaconApi.Outcome`

The answer of a beacon node to a submitted list: a success, or the items that failed.

It follows the [indexed error message] of the Beacon API.

[indexed error message]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/types/http.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

/-- The answer to a submitted list: every item passed, or the items that failed.

Each failure gives the position of its item in the list, and a message. -/
inductive SubmitOutcome where
  /-- Every item passed. -/
  | accepted
  /-- Some items failed, each with its position and a message. -/
  | failed (failures : List (Nat × String))
  deriving DecidableEq, Repr

/-- The position and the message of each item that failed, none for a success. -/
def SubmitOutcome.failures : SubmitOutcome → List (Nat × String)
  | .accepted => []
  | .failed failures => failures

/-- The answer for the failures of the items: a success when there are none. -/
def SubmitOutcome.ofFailures (failures : List (Nat × String)) : SubmitOutcome :=
  -- The source: code 200 when every item passed, else code 400 with the failed items.
  if failures.isEmpty then .accepted else .failed failures

end EthLib.Consensus.BeaconApi
