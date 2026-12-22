module

public import EthLib.Execution.Blocks.SystemCall.Requests
import EthLib.Base.Proofs.Except

/-!
# Proofs: system-call request collection

Reading the request contracts of a block appends each contract's request list in contract order.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork bind_ok_iff)
open EthLib.Execution.Evm (BlockEnvironment)

/-- One request-contract call appends the request list of that contract to the accumulated lists. -/
private theorem readRequest_requestLists {fork : Fork} {env : BlockEnvironment fork}
    {soFar out : RequestsOutput} {contract : RequestContract}
    (ran : readRequest env soFar contract = .ok out) :
    ∃ data : ByteArray,
      out.requestLists = soFar.requestLists ++ requestList contract.requestType data := by
  unfold readRequest readRequestWith at ran
  obtain ⟨callOutput, -, joined⟩ := bind_ok_iff.mp ran
  obtain ⟨body, -, ok⟩ := bind_ok_iff.mp joined
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  exact ⟨callOutput.returnData, ok ▸ rfl⟩

/-- Folding request-contract calls appends each contract's request list in contract order. -/
private theorem foldlM_readRequest_requestLists {fork : Fork} {env : BlockEnvironment fork} :
    (contracts : List RequestContract) → (soFar out : RequestsOutput) →
      contracts.foldlM (readRequest env) soFar = .ok out →
      ∃ datas : List ByteArray,
        datas.length = contracts.length ∧
        out.requestLists = soFar.requestLists ++
          (List.zipWith (fun c d => requestList c.requestType d) contracts datas).flatten
  | [], soFar, out, ran => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ran
    exact ⟨[], rfl, by simp [ran]⟩
  | contract :: rest, soFar, out, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, step, tail⟩ := bind_ok_iff.mp ran
    obtain ⟨data, hstep⟩ := readRequest_requestLists step
    obtain ⟨datas, hlen, hout⟩ := foldlM_readRequest_requestLists rest mid out tail
    refine ⟨data :: datas, by simp [hlen], ?_⟩
    rw [hout, hstep, List.zipWith_cons_cons, List.flatten_cons, List.append_assoc]

/-- The request lists of a block are the per-contract request lists in contract order.

Each request contract of the fork gives its own typed list, or none when it returns no bytes.

None is dropped, reordered or inserted, so the lists follow EIP-7685 order by construction. -/
theorem readRequests_requestLists {fork : Fork} {env : BlockEnvironment fork}
    {body : BodyState} {out : RequestsOutput}
    -- The request-contract calls of the block succeed with output `out`.
    (ran : readRequests env body = .ok out) :
    -- There is one return-data byte string per request contract of the fork.
    ∃ datas : List ByteArray,
      datas.length = (requestContracts fork).length ∧
      -- The output request lists are their typed request lists concatenated in contract order.
      out.requestLists =
        (List.zipWith (fun c d => requestList c.requestType d)
          (requestContracts fork) datas).flatten := by
  obtain ⟨datas, hlen, hout⟩ :=
    foldlM_readRequest_requestLists (requestContracts fork) { body, requestLists := [] } out ran
  exact ⟨datas, hlen, by simpa using hout⟩

end EthLib.Execution.Blocks
