module

public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: the requests a block body produces

Each holds its type byte and at least one byte of data.

From Glamsterdam up to Hegotá, none is an EIP-8483 registration.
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

/-- From Glamsterdam up to Hegotá, a body produces no PQ registration request of EIP-8483. -/
theorem type_ne_pq_of_applyBody {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hf : .glamsterdam ≤ fork) (early : fork < .hegota)
    (h : applyBody config env block start = .ok output) :
    ∀ r ∈ output.requests, r.data[0]? ≠ some RequestType.validatorPqRegistration.toByte ∧
      r.data[0]? ≠ some RequestType.builderPqRegistration.toByte := by
  obtain ⟨_, _, _, withdrawn, _, _, _, _, _, _, hRequests, _⟩ := applyBody_eq_ok h
  have hp : .pectra ≤ fork := Nat.le_trans (by decide : Fork.pectra ≤ .glamsterdam) hf
  obtain ⟨deposits, read, _, hRead, hResult⟩ := (blockRequests_eq_ok hRequests).2 hp
  have hRead' : readRequests env withdrawn = .ok read :=
    (readRequests_of_pectra hp).trans hRead
  -- Before Hegotá the contracts give only the types 1 to 4.
  have hTypes := (readRequests_requests hRead').2
  have hBytes := congrArg (List.map RequestType.toByte)
    (requestContracts_types_of_glamsterdam hf early)
  simp only [List.map_map, Function.comp_def] at hBytes
  rw [hBytes] at hTypes
  have hOut := congrArg RequestsOutput.requestLists hResult
  intro r hr
  change output.requests = requestList RequestType.deposit deposits ++ read.requestLists at hOut
  rw [hOut] at hr
  rcases List.mem_append.mp hr with hd | hs
  · -- A deposit request has type 0.
    rw [(mem_requestList hd).2]
    decide
  · have hType := hTypes.subset (List.mem_map_of_mem hs)
    constructor <;> (intro heq; rw [heq] at hType; revert hType; decide)

end EthLib.Execution.Blocks
