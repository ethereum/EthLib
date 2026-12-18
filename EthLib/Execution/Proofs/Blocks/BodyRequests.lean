module

public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: the requests a block body produces

Each holds its type byte and at least one byte of data.
-/

public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- Each request a body produces holds its type byte and at least one byte of data. -/
theorem size_of_applyBody {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) : ∀ r ∈ output.requests, 1 < r.size := by
  obtain ⟨_, _, _, withdrawn, _, _, _, _, _, _, hRequests, _⟩ := applyBody_eq_ok h
  intro r hr
  by_cases hp : .pectra ≤ fork
  case neg =>
    -- Before Pectra a body produces no request.
    have hNone := congrArg RequestsOutput.requestLists ((blockRequests_eq_ok hRequests).1 hp)
    simp only at hNone
    simp [hNone] at hr
  obtain ⟨deposits, read, _, hRead, hResult⟩ := (blockRequests_eq_ok hRequests).2 hp
  have hRead' : readRequests env withdrawn = .ok read :=
    (readRequests_of_pectra hp).trans hRead
  -- The deposits come first, then the requests that the contracts give.
  have hOut := congrArg RequestsOutput.requestLists hResult
  change output.requests = requestList RequestType.deposit deposits ++ read.requestLists at hOut
  rw [hOut] at hr
  rcases List.mem_append.mp hr with hd | hs
  · exact (mem_requestList hd).1
  · exact (readRequests_requests hRead').1 r hs

end EthLib.Execution.Blocks
