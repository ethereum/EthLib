module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.SimulatedLogs
public import EthLib.Execution.Proofs.Blocks.Unfold
public import Mathlib.Data.List.Forall2

/-!
# Proofs: a simulation reports the logs of each receipt, with transfer logs inserted

Each transaction of a body adds a receipt and a result.

The result reports the logs of the receipt, with transfer logs from `0xee…ee` inserted.

Only blocks before Glamsterdam get such logs.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork bind_ok_iff foldlM_ok_invariant mapError_ok_iff)
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Transactions (Transaction)

variable {fork : Fork}

/-! ## At every fork, each result reports the logs of its receipt, with transfer logs inserted -/

/-- At every fork, a transaction adds a receipt and a result whose logs extend the receipt's. -/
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
      Evm.SimulatedLogsExtend fork result.simulatedLogs receipt.logs := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  refine ⟨_, _, rfl, rfl, ?_⟩
  simpa [makeReceipt, Receipt.logs] using
    Transactions.simulatedLogsExtend_processTransaction txRun.outOk

/-- At every fork, the simulated logs of each result of a body extend the logs of its receipt. -/
theorem applyTransactions_simulatedLogsExtend {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    -- The transactions of the body run from `body` and give `output`.
    (h : applyTransactions env body transactions overrides = .ok output) :
    -- Each result's simulated logs extend the logs of the receipt at the same position.
    List.Forall₂ (fun (result : TransactionResult) (receipt : _ × Receipt fork) =>
        Evm.SimulatedLogsExtend fork result.simulatedLogs receipt.2.logs)
      output.transactionResults output.receipts := by
  refine applyTransactions_invariant
    (fun b : BodyOutput fork => List.Forall₂ (fun (result : TransactionResult)
        (receipt : _ × Receipt fork) =>
          Evm.SimulatedLogsExtend fork result.simulatedLogs receipt.2.logs)
      b.transactionResults b.receipts)
    ?_ .nil h
  intro index before after tx _ hBefore hStep
  rcases applyBodyTransaction_cases hStep with ⟨-, hStep⟩ | ⟨frame, rfl, -, hStep⟩
  · obtain ⟨result, receipt, hResults, hReceipts, hLogs⟩ :=
      applyTransaction_simulatedLogsExtend hStep
    rw [hResults, hReceipts]
    exact List.rel_append hBefore (.cons hLogs .nil)
  · -- A frame transaction reports the logs of its frames, which its receipt holds.
    obtain ⟨_, out, _, hOut, -, -, -, hReceipts, -, hResults⟩ := applyFrameTransaction_eq_ok hStep
    rw [hResults, hReceipts]
    refine List.rel_append hBefore (.cons ?_ .nil)
    rw [processFrameTransaction_logs hOut]
    exact Evm.SimulatedLogsExtend.refl _

/-- At every fork, the simulated logs of each result of a block extend the logs of its receipt. -/
theorem runBody_simulatedLogsExtend {chain : BlockChain} {block : Block fork Transaction}
    {overrides : BodyOverrides} {blobGasPrice : Option Nat} {bodyResult : BodyResult fork}
    -- The body runs with `bodyResult`.
    (h : runBody chain block overrides blobGasPrice = .ok bodyResult) :
    -- Each result's simulated logs extend the logs of the receipt at the same position.
    List.Forall₂ (fun (result : TransactionResult) (receipt : _ × Receipt fork) =>
        Evm.SimulatedLogsExtend fork result.simulatedLogs receipt.2.logs)
      bodyResult.output.transactionResults bodyResult.output.receipts := by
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

/-! ## From Glamsterdam, each result reports the logs of its receipt -/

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
  obtain ⟨result, receipt, hResults, hReceipts, hLogs⟩ := applyTransaction_simulatedLogsExtend h
  exact ⟨result, receipt, hResults, hReceipts, hLogs.eq_of_glamsterdam hfork⟩

/-- Related lists whose related pairs read equal values read equal lists. -/
private theorem map_eq_of_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs) (eq : ∀ a b, R a b → f a = g b) :
    as.map f = bs.map g := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp eq

/-- From Glamsterdam, the result of each transaction of a body reports the logs of its receipt. -/
theorem applyTransactions_simulatedLogs {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (hfork : fork ≥ .glamsterdam)
    (h : applyTransactions env body transactions overrides = .ok output) :
    output.transactionResults.map (·.simulatedLogs) = output.receipts.map (·.2.logs) :=
  map_eq_of_forall₂ (applyTransactions_simulatedLogsExtend h) fun _ _ e => e.eq_of_glamsterdam hfork

/-- From Glamsterdam, each result of a block reports the logs of its receipt. -/
theorem runBody_simulatedLogs {chain : BlockChain} {block : Block fork Transaction}
    {overrides : BodyOverrides} {blobGasPrice : Option Nat} {result : BodyResult fork}
    (hfork : fork ≥ .glamsterdam) (h : runBody chain block overrides blobGasPrice = .ok result) :
    result.output.transactionResults.map (·.simulatedLogs) =
      result.output.receipts.map (·.2.logs) :=
  map_eq_of_forall₂ (runBody_simulatedLogsExtend h) fun _ _ e => e.eq_of_glamsterdam hfork

end EthLib.Execution.Blocks
