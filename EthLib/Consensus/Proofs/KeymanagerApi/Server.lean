module

public import EthLib.Consensus.KeymanagerApi.Server
public import EthLib.Base.Proofs.List

/-!
# Proofs: the path of a call of the Keymanager API

The first question mark of a path starts its query, and the call that signs an exit reads all of it.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean

variable {text : JsonText} {config : ClientConfig} {chain : Option ChainView} {state : KeyState}
  {body : Json} {key route : String}

/-- A call to sign an exit gets the whole query after the first question mark of its path. -/
theorem handleRequest_voluntaryExit {query : String} (noMark : '?' ∉ route.toList)
    (segments : pathSegments route = ["eth", "v1", "validator", key, "voluntary_exit"]) :
    handleRequest text config chain state "POST" (route ++ "?" ++ query) body =
      withPubkey key state fun pubkey => (postVoluntaryExit chain state pubkey query, state) := by
  -- The route holds no question mark, so the path splits at the one before the query.
  have split : (route ++ "?" ++ query).toList.span (· ≠ '?') =
      (route.toList, '?' :: query.toList) := by
    simpa using List.span_append_cons (p := (· ≠ '?')) (r := query.toList)
      (fun c mem => decide_eq_true fun same => noMark (same ▸ mem)) (by simp)
  unfold handleRequest
  rw [split]
  simp only [List.drop_succ_cons, List.drop_zero, String.ofList_toList, segments]

/-- A call to sign an exit whose path has no question mark gets the empty query. -/
theorem handleRequest_voluntaryExit_of_noQuery (noMark : '?' ∉ route.toList)
    (segments : pathSegments route = ["eth", "v1", "validator", key, "voluntary_exit"]) :
    handleRequest text config chain state "POST" route body =
      withPubkey key state fun pubkey => (postVoluntaryExit chain state pubkey "", state) := by
  -- No character of the route is a question mark, so the split keeps all of it.
  have split : route.toList.span (· ≠ '?') = (route.toList, []) :=
    List.span_of_forall fun c mem => decide_eq_true fun same => noMark (same ▸ mem)
  unfold handleRequest
  rw [split]
  simp only [List.drop_nil, String.ofList_toList, segments]

end EthLib.Consensus.KeymanagerApi
