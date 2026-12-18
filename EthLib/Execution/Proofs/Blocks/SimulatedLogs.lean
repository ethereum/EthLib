module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.SimulatedLogs
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: from Glamsterdam, a simulation reports the logs of each receipt

Each transaction of a body adds a receipt and a result.

From Glamsterdam, the result reports the logs of the receipt, and nothing more.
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
  simp [makeReceipt, Receipt.logs, Transactions.simulatedLogs_processTransaction hfork txRun.outOk]

/-- From Glamsterdam, the result of each transaction of a body reports the logs of its receipt. -/
theorem applyTransactions_simulatedLogs {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (hfork : fork ≥ .glamsterdam)
    (h : applyTransactions env body transactions overrides = .ok output) :
    output.transactionResults.map (·.simulatedLogs) = output.receipts.map (·.2.logs) := by
  refine applyTransactions_invariant
    (fun b : BodyOutput fork =>
      b.transactionResults.map (·.simulatedLogs) = b.receipts.map (·.2.logs))
    ?_ rfl h
  intro index before after tx _ hBefore hStep
  rcases applyBodyTransaction_cases hStep with ⟨-, hStep⟩ | ⟨frame, rfl, -, hStep⟩
  · obtain ⟨result, receipt, hResults, hReceipts, hLogs⟩ :=
      applyTransaction_simulatedLogs hfork hStep
    simp [hResults, hReceipts, hBefore, hLogs]
  · -- A frame transaction reports the logs of its frames, which its receipt holds.
    obtain ⟨_, out, _, hOut, -, -, -, hReceipts, -, hResults⟩ := applyFrameTransaction_eq_ok hStep
    simp only [hResults, hReceipts, List.map_append, hBefore, List.map_cons, List.map_nil]
    rw [processFrameTransaction_logs hOut]
    rfl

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

end EthLib.Execution.Blocks
