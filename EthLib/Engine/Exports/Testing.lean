module

public import EthLib.Engine.Testing
public import EthLib.Execution.Exports.Rpc

/-!
# `Exports.Testing`

The C export that answers requests of the execution JSON-RPC API with the testing methods.

The chain view is built as for the export that answers the other methods.
-/

public section

namespace EthLib.Engine.Exports

open EthLib.Exports (Result PyValue pyExport)
open EthLib.Execution.Rpc.Exports (ViewInputs viewOf)
open EthLib.Execution.Rpc (ChainView)

/-- The responses of the chain view that its inputs build, with the testing methods, as text.

Each request runs on the view that the requests before it left. -/
def serveTestingOf (args : ViewInputs × List Nat × List String) :
    Result (List (Option String)) := do
  -- The access lists of the named block numbers are pruned, as for the other methods.
  let view := (← viewOf args.1).pruneAccessLists args.2.1
  -- Each text is read by the total reader of RFC 8259, and a notification gets none.
  let answer (text : String) : StateM ChainView (Option String) := modifyGet fun view =>
    let (response, view) := serveTesting view (Base.Json.ofText text)
    (response.map Base.Json.toText, view)
  -- Each request runs on the view that the requests before it left: a commit moves the head.
  return (args.2.2.mapM answer).run' view

/-- Answer requests from the chain that the arguments build, with the testing methods.

The arguments are those of the export that answers the other methods.

A block that does not decode or fails its transition has the code of its block error.

Any other bad input has code 0. -/
@[export eth_rpc_serve_testing]
def serveTestingExport (args : PyValue) : Result PyValue :=
  pyExport serveTestingOf args

end EthLib.Engine.Exports
