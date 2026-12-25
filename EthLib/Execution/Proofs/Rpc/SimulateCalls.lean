module

public import EthLib.Execution.Proofs.Blocks.SimulatedLogs
public import EthLib.Execution.Proofs.Rpc.SimulateBlocks
import EthLib.Base.Proofs.Forall2

/-!
# Proofs: the transfer logs of `eth_simulateV1`

Without traced transfers, a call reports the logs of its receipt.

The blocks of a simulation, with their headers, do not depend on traced transfers.

Only the logs of the call results read that choice.

Take a simulation whose blocks are each from Glamsterdam or without transactions.

It gives the same answer with transfers traced or not.

Before Glamsterdam, tracing can insert transfer logs from `0xee…ee` among the logs of each call.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base (Fork bind_ok_iff mapError_ok_iff)
open EthLib.Execution.Blocks

/-- Without traced transfers, a call reports the logs of its receipt. -/
theorem callLogs_false {fork : Fork} (receipt : Receipt fork) (result : TransactionResult) :
    callLogs false receipt result = receipt.logs := rfl

/-- The first components of a prefix of a zip are the prefix of the first list. -/
private theorem map_fst_take_zip {α β γ : Type} (f : α → γ) :
    ∀ (n : Nat) (as : List α) (bs : List β), n ≤ bs.length →
      ((as.zip bs).take n).map (fun p => f p.1) = (as.take n).map f
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | n + 1, a :: as, b :: bs, h => by
    simp only [List.zip_cons_cons, List.take_succ_cons, List.map_cons]
    rw [map_fst_take_zip f n as bs (by simpa using h)]
  | _ + 1, _ :: _, [], h => by simp at h

/-- Without traced transfers, a call reports the log objects of its receipt, numbered alike.

The logs of the receipts before it number those before its own. -/
theorem callLogInfos_false {b : SimulatedBlock} {index : Nat} (h : index ≤ b.results.length)
    (hash : Base.Hash32) (receipt : Receipt b.record.fork) (result : TransactionResult) :
    b.callLogInfos false index hash receipt result =
      b.record.logInfos index (b.record.logsBefore index) hash receipt.logs := by
  unfold SimulatedBlock.callLogInfos SimulatedBlock.firstLog BlockRecord.logsBefore
  congr 1
  simp only [callLogs, Bool.false_eq_true, ↓reduceIte]
  exact congrArg List.sum
    (map_fst_take_zip (fun x : _ × Receipt b.record.fork => x.2.logs.length) index _ _ h)

/-- The blocks of a simulation, with their headers, never read whether transfers are traced. -/
theorem simulateBlocks_traceTransfers (v : ChainView) (payload : SimulatePayload)
    (p : BlockParam) (choices : SimulateChoices) (trace : Bool) :
    v.simulateBlocks { payload with traceTransfers := trace } p choices =
      v.simulateBlocks payload p choices := rfl

/-- Two lists with equal images pair each element with one of the same image. -/
private theorem map_eq_of_mem_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {as : List α} {bs : List β}, as.map f = bs.map g → ∀ a b, (a, b) ∈ as.zip bs → f a = g b
  | [], _, _, _, _, mem => by simp at mem
  | _ :: _, [], _, _, _, mem => by simp at mem
  | a' :: as, b' :: bs, same, a, b, mem => by
    simp only [List.map_cons, List.cons.injEq] at same
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact same.1
    · exact map_eq_of_mem_zip same.2 a b mem

/-- When each result reports the logs of its receipt, traced transfers change no call result. -/
theorem callsJson_trace {b : SimulatedBlock}
    (h : b.results.map (·.simulatedLogs) = b.record.receipts.map (·.2.logs)) :
    b.callsJson true = b.callsJson false := by
  have first : ∀ index, b.firstLog true index = b.firstLog false index := by
    intro index
    unfold SimulatedBlock.firstLog
    congr 1
    apply List.map_congr_left
    rintro ⟨⟨_, receipt⟩, result⟩ mem
    have inner := List.mem_of_mem_take mem
    simp only [(map_eq_of_mem_zip h.symm _ _ inner).symm, callLogs, ↓reduceIte,
      Bool.false_eq_true]
  unfold SimulatedBlock.callsJson
  dsimp only
  congr 1
  apply EthLib.Base.mapM_congr
  intro ⟨⟨tx, ⟨type, receipt⟩, result⟩, index⟩ mem
  have inner := (List.of_mem_zip
    (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))).2
  have same : callLogs true receipt result = callLogs false receipt result :=
    (map_eq_of_mem_zip h.symm (type, receipt) result inner).symm
  simp only [SimulatedBlock.callLogInfos, first, same]

/-- A simulated block from Glamsterdam is the same with transfers traced or not. -/
theorem simulateBlock_json_trace {chain chain' : BlockChain} {base : RecentBlock} {fork : Fork}
    {number time : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {budget budget' : Nat}
    {b : SimulatedBlock} (hfork : fork ≥ .glamsterdam)
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b)) (full validated : Bool) :
    b.json full validated true = b.json full validated false := by
  simp only [simulateBlock] at h
  split at h
  · simp only [bind_ok_iff, mapError_ok_iff] at h
    obtain ⟨-, -, _, -, -, -, -, -, -, -, _, -, res, hres, _, -, hEq⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq
    obtain ⟨-, -, hb⟩ := hEq
    -- From Glamsterdam, the receipts already hold the transfer logs of EIP-7708.
    have same := callsJson_trace (b := b) (by rw [← hb]; exact runBody_simulatedLogs hfork hres)
    unfold SimulatedBlock.json
    rw [same]
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A call of a simulated block reports its untraced logs, in order, among its traced ones.

Tracing inserts only transfer logs from `0xee…ee`, and only before Glamsterdam. -/
theorem simulateBlock_callLogs {chain chain' : BlockChain} {base : RecentBlock} {fork : Fork}
    {number time : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {budget budget' : Nat}
    {b : SimulatedBlock}
    -- The block simulates to `b`.
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b)) :
    -- Each result's logs with traced transfers extend those without, at the same position.
    List.Forall₂ (fun (result : TransactionResult) (receipt : _ × Receipt b.record.fork) =>
        Evm.SimulatedLogsExtend b.record.fork (callLogs true receipt.2 result)
          (callLogs false receipt.2 result))
      b.results b.record.receipts := by
  simp only [simulateBlock] at h
  split at h
  · simp only [bind_ok_iff, mapError_ok_iff] at h
    obtain ⟨-, -, _, -, -, -, -, -, -, -, _, -, res, hres, _, -, hEq⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq
    obtain ⟨-, -, rfl⟩ := hEq
    simpa only [callLogs, ↓reduceIte, Bool.false_eq_true] using runBody_simulatedLogsExtend hres
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A block without transactions has an empty list of call results, with transfers traced or not. -/
theorem callsJson_nil {b : SimulatedBlock} (h : b.record.block.transactions = []) (trace : Bool) :
    b.callsJson trace = .ok (.arr #[]) := by
  simp [SimulatedBlock.callsJson, h, pure, Except.pure, bind, Except.bind]

/-- A block without transactions is the same with transfers traced or not. -/
theorem json_trace_of_nil {b : SimulatedBlock} (h : b.record.block.transactions = [])
    (full validated : Bool) : b.json full validated true = b.json full validated false := by
  unfold SimulatedBlock.json
  rw [callsJson_nil h, callsJson_nil h]

/-- A simulation gives the same answer with transfers traced or not.

It needs each block that the simulation gives to be from Glamsterdam or to have no transactions.

A failed simulation gives the same error both ways. -/
theorem simulate_traceTransfers_of_glamsterdam_le_or_nil {v : ChainView}
    {payload : SimulatePayload} {p : BlockParam} {choices : SimulateChoices}
    (hfork : ∀ blocks, v.simulateBlocks payload p choices = .ok blocks →
      ∀ b ∈ blocks, .glamsterdam ≤ b.record.fork ∨ b.record.block.transactions = [])
    (trace : Bool) :
    v.simulate { payload with traceTransfers := trace } p choices =
      v.simulate payload p choices := by
  cases h : v.simulateBlocks payload p choices with
  | error e =>
    simp only [ChainView.simulate, simulateBlocks_traceTransfers, h, bind, Except.bind]
  | ok blocks =>
    have same : ∀ b ∈ blocks, ∀ t : Bool,
        b.json payload.returnFullTransactions payload.validation t =
          b.json payload.returnFullTransactions payload.validation false := by
      intro b hb t
      cases t
      · rfl
      · rcases hfork blocks h b hb with hFork | hNil
        · obtain ⟨_, _, _, _, _, _, _, _, _, hBlk⟩ := simulateBlocks_mem_exists h b hb
          exact simulateBlock_json_trace hFork hBlk _ _
        · exact json_trace_of_nil hNil _ _
    have agree := EthLib.Base.mapM_congr (xs := blocks)
      (φ := (·.json payload.returnFullTransactions payload.validation trace))
      (g := (·.json payload.returnFullTransactions payload.validation payload.traceTransfers))
      fun b hb => (same b hb trace).trans (same b hb payload.traceTransfers).symm
    simp only [ChainView.simulate, simulateBlocks_traceTransfers, h]
    exact congrArg (fun r : Except Serialization.JsonRpc.RpcError (List Lean.Json) =>
      r >>= fun l => pure (Lean.Json.arr l.toArray)) agree

/-- A simulation from Glamsterdam gives the same answer with transfers traced or not.

It needs each block that the simulation gives, gap blocks included, to be from Glamsterdam.

A failed simulation gives the same error both ways. -/
theorem simulate_traceTransfers {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices}
    (hfork : ∀ blocks, v.simulateBlocks payload p choices = .ok blocks →
      ∀ b ∈ blocks, .glamsterdam ≤ b.record.fork) (trace : Bool) :
    v.simulate { payload with traceTransfers := trace } p choices =
      v.simulate payload p choices :=
  simulate_traceTransfers_of_glamsterdam_le_or_nil
    (fun blocks h b hb => .inl (hfork blocks h b hb)) trace

/-- A simulation gives the same answer with transfers traced or not.

It needs each block of the plan to be from Glamsterdam or to have no calls.

A gap block needs nothing, since it has no calls.

A failed simulation gives the same error both ways. -/
theorem simulate_traceTransfers_of_plan {v : ChainView} {payload : SimulatePayload}
    {p : BlockParam} {choices : SimulateChoices}
    (hCalls : ∀ plan, v.planSimulate payload p choices = .ok plan →
      ∀ x ∈ plan.blocks, .glamsterdam ≤ x.2 ∨ x.1.request.calls = []) (trace : Bool) :
    v.simulate { payload with traceTransfers := trace } p choices =
      v.simulate payload p choices :=
  simulate_traceTransfers_of_glamsterdam_le_or_nil
    (simulateBlocks_glamsterdam_le_or_nil hCalls) trace

/-- A simulation gives the same answer with transfers traced or not. -/
theorem simulate_traceTransfers_of_base {v : ChainView} {payload : SimulatePayload}
    -- Take the block parameter and the choices of the node.
    {p : BlockParam} {choices : SimulateChoices}
    -- The active fork at the header of the base block of each plan is Glamsterdam or later.
    (hBase : ∀ plan, v.planSimulate payload p choices = .ok plan →
      ∃ fork, v.config.activeFork plan.base.block.header.number
        plan.base.block.header.timestamp.toNat = some fork ∧ .glamsterdam ≤ fork)
    -- Whether transfers are traced.
    (trace : Bool) :
    -- The answer is the same either way, and a failed simulation gives the same error.
    v.simulate { payload with traceTransfers := trace } p choices =
      v.simulate payload p choices :=
  simulate_traceTransfers_of_plan (fun plan h x hx =>
    let ⟨_, hFork, hGlamsterdam⟩ := hBase plan h
    .inl (Nat.le_trans hGlamsterdam (planSimulate_fork_le h hFork x hx))) trace

/-- With ordered forks, all call blocks are from Glamsterdam exactly when the first, if any, is. -/
private theorem glamsterdam_le_or_nil_iff_first {blocks : List (PlannedBlock × Fork)}
    -- The forks never decrease along the list.
    (ordered : blocks.Pairwise (fun a b => a.2 ≤ b.2)) :
    -- Every block is from Glamsterdam or has no calls.
    (∀ x ∈ blocks, .glamsterdam ≤ x.2 ∨ x.1.request.calls = []) ↔
      -- The first block with calls, if any, is from Glamsterdam.
      ∀ first ∈ blocks.find? (fun x => !x.1.request.calls.isEmpty), .glamsterdam ≤ first.2 := by
  induction blocks with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨headLe, tailOrder⟩ := List.pairwise_cons.mp ordered
    by_cases noCalls : head.1.request.calls = []
    · simpa [noCalls] using ih tailOrder
    · have nonempty : head.1.request.calls.isEmpty = false := by simpa using noCalls
      simp only [List.find?_cons, nonempty, Bool.not_false, Option.mem_def, Option.some.injEq,
        forall_eq']
      constructor
      · intro every
        exact (every head (by simp)).resolve_right noCalls
      · intro start x member
        rcases List.mem_cons.mp member with rfl | later
        · exact .inl start
        · exact .inl (Nat.le_trans start (headLe x later))

/-- In a plan, all call blocks are from Glamsterdam exactly when the first, if any, is. -/
theorem planSimulate_glamsterdam_le_or_nil_iff_first {v : ChainView} {payload : SimulatePayload}
    -- Take the block parameter, the choices of the node and the plan.
    {p : BlockParam} {choices : SimulateChoices} {plan : SimulatePlan}
    -- Planning the simulation gives `plan`.
    (h : v.planSimulate payload p choices = .ok plan) :
    -- Every block of the plan is from Glamsterdam or has no calls.
    (∀ x ∈ plan.blocks, .glamsterdam ≤ x.2 ∨ x.1.request.calls = []) ↔
      -- The first planned block with calls, if any, is from Glamsterdam.
      ∀ first ∈ plan.blocks.find? (fun x => !x.1.request.calls.isEmpty),
        .glamsterdam ≤ first.2 :=
  glamsterdam_le_or_nil_iff_first (planSimulate_forks_pairwise h)

/-- A simulation gives the same answer with transfers traced or not.

It needs the first planned block with calls, if any, to be from Glamsterdam. -/
theorem simulate_traceTransfers_of_first_calls {v : ChainView} {payload : SimulatePayload}
    -- Take the block parameter and the choices of the node.
    {p : BlockParam} {choices : SimulateChoices}
    -- In each plan, the first planned block with calls, if any, is from Glamsterdam.
    (firstCalls : ∀ plan, v.planSimulate payload p choices = .ok plan →
      ∀ first ∈ plan.blocks.find? (fun x => !x.1.request.calls.isEmpty),
        .glamsterdam ≤ first.2)
    -- Whether transfers are traced.
    (trace : Bool) :
    -- The answer is the same either way, and a failed simulation gives the same error.
    v.simulate { payload with traceTransfers := trace } p choices =
      v.simulate payload p choices :=
  simulate_traceTransfers_of_plan (fun plan h =>
    (planSimulate_glamsterdam_le_or_nil_iff_first h).mpr (firstCalls plan h)) trace

/-! ## Traced and untraced answers of a block, less the logs from `0xee…ee`

Suppose that no receipt log comes from `0xee…ee`.

Then a block's traced answer less those logs, with the rest numbered again, is its untraced one.

A whole simulation needs this only for its blocks before Glamsterdam. -/

/-- The block with the logs from `0xee…ee` dropped from the simulated logs of each result. -/
def SimulatedBlock.dropTransferLogs (b : SimulatedBlock) : SimulatedBlock :=
  { b with results := b.results.map fun result =>
      { result with simulatedLogs := result.simulatedLogs.filter fun log =>
          log.address != Evm.SIMULATED_TRANSFER_ADDRESS } }

/-- Without traced transfers, dropping the logs from `0xee…ee` changes no call result. -/
theorem callsJson_false_dropTransferLogs (b : SimulatedBlock) :
    b.dropTransferLogs.callsJson false = b.callsJson false := by
  have first : ∀ index, b.dropTransferLogs.firstLog false index = b.firstLog false index := by
    intro index
    simp [SimulatedBlock.firstLog, SimulatedBlock.dropTransferLogs, callLogs, List.zip_map_right,
      Function.comp_def]
  unfold SimulatedBlock.callsJson
  simp only [SimulatedBlock.callLogInfos, first]
  simp [SimulatedBlock.dropTransferLogs, List.zip_map_right, List.zipIdx_map, Function.comp_def,
    callLogs, callResultJson]

/-- Filtering out `0xee…ee` yields the receipt logs of each call exactly when none is from it. -/
theorem simulateBlock_filter_logs_iff {chain chain' : BlockChain} {base : RecentBlock}
    {fork : Fork} {number time : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {budget budget' : Nat} {b : SimulatedBlock}
    -- The block simulates to `b`.
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b)) :
    -- Filtering the traced logs of each call gives its receipt logs, in the order of the calls.
    b.results.map (fun result => result.simulatedLogs.filter fun log =>
        log.address != Evm.SIMULATED_TRANSFER_ADDRESS) = b.record.receipts.map (·.2.logs) ↔
      -- No receipt contains a log from the address that tracing uses.
      ∀ receipt ∈ b.record.receipts, ∀ log ∈ receipt.2.logs,
        log.address ≠ Evm.SIMULATED_TRANSFER_ADDRESS := by
  constructor
  · intro same receipt member log logged
    -- Every list on the filtered side excludes the address, even for repeated receipts.
    have seen : receipt.2.logs ∈ b.record.receipts.map (·.2.logs) :=
      List.mem_map.mpr ⟨receipt, member, rfl⟩
    rw [← same] at seen
    obtain ⟨result, _, eq⟩ := List.mem_map.mp seen
    rw [← eq] at logged
    simpa using (List.mem_filter.mp logged).2
  · intro clean
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (Base.forall₂_imp_of_mem (simulateBlock_callLogs h).flip fun receipt _ member extended =>
      (extended.eq_filter (clean receipt member)).symm).flip

/-- Without traced transfers, a simulated block answers as with them, less the transfer logs.

The logs from `0xee…ee` are dropped from each call, and the logs left are numbered again.

It assumes that no receipt log of the block comes from `0xee…ee`.

Code at that address, from the chain or from a state override, can emit such a log. -/
theorem simulateBlock_json_dropTransferLogs {chain chain' : BlockChain} {base : RecentBlock}
    {fork : Fork} {number time : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {budget budget' : Nat} {b : SimulatedBlock}
    -- The block simulates to `b`.
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b))
    -- No log of a receipt of `b` comes from `0xee…ee`.
    (noSimulatedAddress : ∀ receipt ∈ b.record.receipts, ∀ log ∈ receipt.2.logs,
      log.address ≠ Evm.SIMULATED_TRANSFER_ADDRESS)
    -- Whether the transactions are given in full, and whether the simulation validates.
    (full validated : Bool) :
    -- The untraced answer is the traced answer of `b` without the transfer logs.
    b.json full validated false = b.dropTransferLogs.json full validated true := by
  -- Each receipt holds the simulated logs of its result, less those from `0xee…ee`.
  have logs : b.results.map (fun result => result.simulatedLogs.filter fun log =>
      log.address != Evm.SIMULATED_TRANSFER_ADDRESS) = b.record.receipts.map (·.2.logs) := by
    exact (simulateBlock_filter_logs_iff h).mpr noSimulatedAddress
  have traced := callsJson_trace (b := b.dropTransferLogs)
    (by simpa [SimulatedBlock.dropTransferLogs, Function.comp_def] using logs)
  unfold SimulatedBlock.json
  rw [traced, callsJson_false_dropTransferLogs]
  rfl

/-- A simulation without tracing agrees with a traced one filtered only before Glamsterdam.

It assumes that no receipt log of a block before Glamsterdam comes from `0xee…ee`. -/
theorem simulate_dropTransferLogs {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices}
    -- For each block returned by the simulation, including any gap block.
    (clean : ∀ blocks, v.simulateBlocks payload p choices = .ok blocks → ∀ b ∈ blocks,
      -- Only before Glamsterdam must receipt logs avoid the address that tracing uses.
      b.record.fork < .glamsterdam → ∀ receipt ∈ b.record.receipts, ∀ log ∈ receipt.2.logs,
        log.address ≠ Evm.SIMULATED_TRANSFER_ADDRESS) :
    -- The whole answer without traced transfers, including any error.
    v.simulate { payload with traceTransfers := false } p choices =
      -- Simulate with tracing enabled.
      (do
        let blocks ← v.simulateBlocks { payload with traceTransfers := true } p choices
        -- Remove the extra logs before numbering the calls' logs within each block.
        let items ← blocks.mapM fun b =>
          let kept := if b.record.fork < .glamsterdam then b.dropTransferLogs else b
          kept.json payload.returnFullTransactions payload.validation true
        return .arr items.toArray) := by
  simp only [ChainView.simulate, simulateBlocks_traceTransfers]
  cases ran : v.simulateBlocks payload p choices with
  | error => rfl
  | ok blocks =>
    have same := EthLib.Base.mapM_congr (xs := blocks)
      (φ := (·.json payload.returnFullTransactions payload.validation false))
      (g := fun b =>
        (if b.record.fork < .glamsterdam then b.dropTransferLogs else b).json
          payload.returnFullTransactions payload.validation true) fun b member => by
      obtain ⟨_, _, _, _, _, _, _, _, _, step⟩ := simulateBlocks_mem_exists ran b member
      split
      · rename_i before
        exact simulateBlock_json_dropTransferLogs step (clean blocks ran b member before) _ _
      · -- From Glamsterdam tracing leaves all logs alone, whatever their address.
        rename_i later
        exact (simulateBlock_json_trace (Nat.le_of_not_lt later) step _ _).symm
    exact congrArg (fun r : Except Serialization.JsonRpc.RpcError (List Lean.Json) =>
      r >>= fun items => pure (Lean.Json.arr items.toArray)) same

end EthLib.Execution.Rpc
