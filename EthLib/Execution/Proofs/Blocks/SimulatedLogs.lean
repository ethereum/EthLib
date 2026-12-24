module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.SimulatedLogs
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: from Glamsterdam, a simulation reports the logs of each receipt

Each transaction of a body adds a receipt and a result.

From Glamsterdam, the result reports the logs of the receipt, and nothing more.

At every fork, it reports them with logs from `0xee…ee` inserted.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork bind_ok_iff foldlM_ok_invariant mapError_ok_iff)
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Transactions (Transaction)

variable {fork : Fork}

/-- From Glamsterdam, a transaction adds a receipt and a result that reports its logs. -/
theorem applyTransaction_simulatedLogs {env : BlockEnvironment fork} {index : Nat}
    -- The outputs of the body before and after the transaction, the transaction and overrides.
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    -- The fork is Glamsterdam or later.
    (hfork : fork ≥ .glamsterdam)
    -- The transaction at that index runs on the output `before` and gives the output `after`.
    (h : applyTransaction env index before tx overrides = .ok after) :
    -- There are a result and a receipt of the transaction.
    ∃ (result : TransactionResult) (receipt : Receipt fork),
      -- The results gain that result at the end.
      after.transactionResults = before.transactionResults ++ [result] ∧
      -- The receipts gain that receipt at the end, with the type of the transaction.
      after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
      -- The logs that the result reports are the logs of the receipt.
      result.simulatedLogs = receipt.logs := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  refine ⟨_, _, rfl, rfl, ?_⟩
  -- From Glamsterdam, the run reports the logs that its receipt holds.
  simp [makeReceipt, Transactions.simulatedLogs_processTransaction hfork txRun.outOk]

/-- From Glamsterdam, the result of each transaction of a body reports the logs of its receipt. -/
theorem applyTransactions_simulatedLogs {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (hfork : fork ≥ .glamsterdam)
    (h : applyTransactions env body transactions overrides = .ok output) :
    output.transactionResults.map (·.simulatedLogs) = output.receipts.map (·.2.logs) := by
  refine foldlM_ok_invariant
    (fun b : BodyOutput fork =>
      b.transactionResults.map (·.simulatedLogs) = b.receipts.map (·.2.logs))
    ?_ rfl h
  rintro before ⟨tx, index⟩ after hBefore hStep
  obtain ⟨result, receipt, hResults, hReceipts, hLogs⟩ := applyTransaction_simulatedLogs hfork hStep
  simp [hResults, hReceipts, hBefore, hLogs]

/-- From Glamsterdam, each result of a block reports the logs of its receipt. -/
theorem runBody_simulatedLogs {chain : BlockChain} {block : Block fork Transaction}
    {overrides : BodyOverrides} {blobGasPrice : Option Nat} {result : BodyResult fork}
    (hfork : fork ≥ .glamsterdam) (h : runBody chain block overrides blobGasPrice = .ok result) :
    result.output.transactionResults.map (·.simulatedLogs) =
      result.output.receipts.map (·.2.logs) := by
  rw [runBody_unfold] at h
  obtain ⟨hashes, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, hOutput, h⟩ := bind_ok_iff.mp h
  obtain ⟨roots, -, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨-, body, txs, -, -, hTxs, hOutput⟩ := applyBody_toBodyOutput hOutput
  have hResults : output.transactionResults = txs.transactionResults :=
    (congrArg BodyOutput.transactionResults hOutput).trans rfl
  have hReceipts : output.receipts = txs.receipts :=
    (congrArg BodyOutput.receipts hOutput).trans rfl
  rw [hResults, hReceipts]
  exact applyTransactions_simulatedLogs hfork hTxs

/-! ## At every fork, each result reports the logs of its receipt, with logs of moves inserted -/

/-- A related pair at the end of two related lists gives related lists. -/
private theorem forall₂_append_singleton {α β : Type} {R : α → β → Prop} {a : α} {b : β} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → R a b →
      List.Forall₂ R (as ++ [a]) (bs ++ [b])
  | _, _, .nil, h => .cons h .nil
  | _, _, .cons r rest, h => .cons r (forall₂_append_singleton rest h)

/-- At every fork, a transaction adds a receipt and a result whose simulated logs extend its logs.
-/
theorem applyTransaction_simulatedLogsExtend {env : BlockEnvironment fork} {index : Nat}
    -- The outputs of the body before and after the transaction, the transaction and overrides.
    {before after : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    -- The transaction at that index runs on the output `before` and gives the output `after`.
    (h : applyTransaction env index before tx overrides = .ok after) :
    -- There are a result and a receipt of the transaction.
    ∃ (result : TransactionResult) (receipt : Receipt fork),
      -- The results gain that result at the end.
      after.transactionResults = before.transactionResults ++ [result] ∧
      -- The receipts gain that receipt at the end, with the type of the transaction.
      after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
      -- The logs that the result reports extend the logs of the receipt.
      Evm.SimulatedLogsExtend result.simulatedLogs receipt.logs := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  refine ⟨_, _, rfl, rfl, ?_⟩
  simpa [makeReceipt] using Transactions.simulatedLogsExtend_processTransaction txRun.outOk

/-- At every fork, the simulated logs of each result of a body extend the logs of its receipt. -/
theorem applyTransactions_simulatedLogsExtend {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (h : applyTransactions env body transactions overrides = .ok output) :
    List.Forall₂ (fun (result : TransactionResult) (receipt : _ × Receipt fork) =>
        Evm.SimulatedLogsExtend result.simulatedLogs receipt.2.logs)
      output.transactionResults output.receipts := by
  refine foldlM_ok_invariant
    (fun b : BodyOutput fork => List.Forall₂ (fun (result : TransactionResult)
        (receipt : _ × Receipt fork) =>
          Evm.SimulatedLogsExtend result.simulatedLogs receipt.2.logs)
      b.transactionResults b.receipts)
    ?_ .nil h
  rintro before ⟨tx, index⟩ after hBefore hStep
  obtain ⟨result, receipt, hResults, hReceipts, hLogs⟩ := applyTransaction_simulatedLogsExtend hStep
  rw [hResults, hReceipts]
  exact forall₂_append_singleton hBefore hLogs

/-- At every fork, the simulated logs of each result of a block extend the logs of its receipt.

The inserted logs come from `SIMULATED_TRANSFER_ADDRESS`.

The logs of the receipt keep their order. -/
theorem runBody_simulatedLogsExtend {chain : BlockChain} {block : Block fork Transaction}
    {overrides : BodyOverrides} {blobGasPrice : Option Nat} {result : BodyResult fork}
    -- The body runs with `result`.
    (h : runBody chain block overrides blobGasPrice = .ok result) :
    -- Each result's simulated logs extend the logs of the receipt at the same position.
    List.Forall₂ (fun (tr : TransactionResult) (receipt : _ × Receipt fork) =>
        Evm.SimulatedLogsExtend tr.simulatedLogs receipt.2.logs)
      result.output.transactionResults result.output.receipts := by
  rw [runBody_unfold] at h
  obtain ⟨hashes, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, hOutput, h⟩ := bind_ok_iff.mp h
  obtain ⟨roots, -, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨-, body, txs, -, -, hTxs, hOutput⟩ := applyBody_toBodyOutput hOutput
  have hResults : output.transactionResults = txs.transactionResults :=
    (congrArg BodyOutput.transactionResults hOutput).trans rfl
  have hReceipts : output.receipts = txs.receipts :=
    (congrArg BodyOutput.receipts hOutput).trans rfl
  rw [hResults, hReceipts]
  exact applyTransactions_simulatedLogsExtend hTxs

end EthLib.Execution.Blocks
