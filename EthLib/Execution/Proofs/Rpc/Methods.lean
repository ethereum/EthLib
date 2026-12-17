module

public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.Rpc.Request

/-!
# Proofs: the methods of the chain view

A notification gets no response, as section 4.1 of JSON-RPC 2.0 requires.

An answer that keeps a property of its state keeps it over a request or a batch.

An object whose parameters are neither an array nor an object gets an invalid request error.

A request of a method that the view does not serve gets the error of a method not found.

The header of the tag `pending` is `null`, and any other block parameter gives its block's header.

In a valid view, the header object of a block is what the writer of headers writes for it.

So the reader of headers reads it back, and its names are those of the fork of the block.
-/

public section

namespace EthLib.Execution.Rpc.ChainView

open Lean (Json)
open EthLib.Serialization.JsonRpc (optionJson RpcError)

/-- A notification gets no response. -/
theorem answerJson_notification (v : ChainView) {j : Json} (h : isNotification j = true) :
    v.answerJson j = none := by
  unfold answerJson answerJsonWith
  simp only [h, ↓reduceIte]
  split <;> rfl

/-- An object whose parameters are neither an array nor an object gets an invalid request error. -/
theorem answerJson_of_unstructured_params (v : ChainView) {kvs : Std.TreeMap.Raw String Json}
    {params : Json} (hp : kvs.toList.lookup "params" = some params)
    (harr : ∀ items, params ≠ .arr items) (hobj : ∀ fields, params ≠ .obj fields) :
    ∃ reason, v.answerJson (.obj kvs) = some (responseJson
      { id := idOf (.obj kvs), outcome := .error (RpcError.invalidRequest reason) }) := by
  -- The parameters take the last case of the match, so the object is no notification.
  have hn : isNotification (.obj kvs) = false := by
    cases params <;> simp_all [isNotification]
  -- The reader of requests takes only parameters that are missing or an array.
  cases hr : request (.obj kvs) with
  | error reason => exact ⟨reason, by simp [answerJson, answerJsonWith, hn, hr]; rfl⟩
  | ok r =>
    obtain ⟨_, he, -, -, -, -, hparams⟩ := request_eq_ok_iff.mp hr
    cases he
    rcases hparams with ⟨habsent, -⟩ | hgiven
    · simp [hp] at habsent
    · exact absurd (Option.some.inj (hp.symm.trans hgiven)) (harr _)

/-- A request of a method that the view does not serve fails with the code of a method not found. -/
theorem dispatchMethod_unknown (v : ChainView) {method : String} (params : List Json)
    -- The method is none of the methods that the view serves.
    (h : method ∉ ["eth_blockNumber", "eth_chainId", "eth_config", "net_version",
      "eth_getTransactionByHash",
      "eth_getTransactionByBlockHashAndIndex", "eth_getTransactionByBlockNumberAndIndex",
      "eth_getHeaderByHash", "eth_getHeaderByNumber", "eth_getBlockByHash", "eth_getBlockByNumber",
      "eth_getBlockTransactionCountByHash", "eth_getBlockTransactionCountByNumber",
      "eth_getTransactionReceipt", "eth_getBlockReceipts", "eth_getLogs", "eth_getBalance",
      "eth_getTransactionCount", "eth_getCode", "eth_getStorageAt", "eth_getStorageValues",
      "eth_getProof", "eth_call", "eth_estimateGas", "eth_createAccessList",
      "eth_feeHistory", "eth_baseFee", "eth_blobBaseFee", "eth_capabilities",
      "eth_sendRawTransaction",
      "debug_getRawHeader", "debug_getRawBlock", "debug_getRawTransaction",
      "debug_getRawReceipts",
      "eth_getBlockAccessList", "debug_getRawBlockAccessList", "eth_simulateV1",
      "debug_traceTransaction", "debug_traceBlockByNumber", "debug_traceBlockByHash",
      "debug_traceCall"]) :
    -- The request fails with the code of a method not found, and the error names the method.
    v.dispatchMethod method params = .error (methodNotFound.toRpcError (some method)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold dispatchMethod
  split <;> first | rfl | simp_all

/-- The header of the tag `pending` is `null`. -/
theorem headerByNumber_pending (v : ChainView) : v.headerByNumber (.tag .pending) = .ok .null :=
  rfl

/-- Any other block parameter gives the header object of the block that it resolves to.

It gives `null` for no block, and the error of the resolution when there is one. -/
theorem headerByNumber_of_ne {v : ChainView} {p : BlockParam} (hp : p ≠ .tag .pending) :
    v.headerByNumber p = optionJson headerObject <$> v.resolve p := by
  unfold headerByNumber
  split
  · exact absurd rfl hp
  · rfl

/-- The writer gives the header object of a block whose kept hash is that of its header. -/
theorem headerJson_eq_headerObject {r : BlockRecord} (h : r.block.header.hash = .ok r.hash) :
    headerJson r.block.header = .ok (headerObject r) := by
  simp only [headerJson, headerObject, h]
  rfl

/-- In a valid view, the header object of each block that the node holds is what the writer gives.

That holds for the canonical blocks, the other blocks and the pending block. -/
theorem Valid.headerJson_eq {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {r : BlockRecord} (hr : r ∈ v.canonical ++ v.side ∨ v.pending = some r) :
    headerJson r.block.header = .ok (headerObject r) := by
  rcases hr with hr | hr
  · exact headerJson_eq_headerObject (hv.hash r hr)
  · exact headerJson_eq_headerObject (hv.pending r hr).1

/-- A request that its reader rejects gets the code of invalid parameters, `-32602`. -/
theorem dispatchMethod_simulate_rejected (v : ChainView) {s : Json} {rest : List Json}
    {reason : String}
    (h : simulatePayload s = .error reason) :
    v.dispatchMethod "eth_simulateV1" (s :: rest) = .error (RpcError.invalidParams reason) := by
  simp [dispatchMethod, readParam, h, Except.mapError, bind, Except.bind]

/-- An answer of requests in a state that keeps a property keeps it over one JSON value. -/
theorem answerJsonWith_preserves {σ : Type} {P : σ → Prop}
    {answer : Request → StateM σ Response} (h : ∀ r s, P s → P ((answer r).run s).2) (j : Json)
    {s : σ} (hs : P s) :
    P ((answerJsonWith answer j).run s).2 := by
  unfold answerJsonWith
  split
  · split
    · exact h _ s hs
    · exact hs
  · split
    · exact hs
    · exact h _ s hs

/-- A step in a state that keeps a property keeps it over a list. -/
private theorem filterMapM_preserves {σ α β : Type} {P : σ → Prop} {f : α → StateM σ (Option β)}
    (h : ∀ a s, P s → P ((f a).run s).2) (l : List α) {s : σ} (hs : P s) :
    P ((l.filterMapM f).run s).2 := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    simp only [List.filterMapM_cons, StateT.run_bind]
    have h1 := h a s hs
    generalize StateT.run (f a) s = p at h1 ⊢
    obtain ⟨o, s1⟩ := p
    cases o with
    | none => exact ih h1
    | some b => exact ih h1

/-- An answer in a state that keeps a property keeps it over a request or a batch. -/
theorem serveWith_preserves {σ : Type} {P : σ → Prop} {answer : Request → StateM σ Response}
    (h : ∀ r s, P s → P ((answer r).run s).2) (request : Except String Json) {s : σ}
    (hs : P s) :
    P ((serveWith answer request).run s).2 := by
  unfold serveWith
  split
  · exact hs
  · split
    · exact hs
    · exact filterMapM_preserves (answerJsonWith_preserves h) _ hs
  · exact answerJsonWith_preserves h _ hs
end EthLib.Execution.Rpc.ChainView
