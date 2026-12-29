module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.LoggedMoves

/-!
# Proofs: the transfer logs of a transaction receipt

From Glamsterdam, each transfer that takes effect has one [EIP-7708][transfer] log, in order.

Code at the system address could emit a log with the same fields.

[transfer]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#eth-transfer-logs
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.Evm (BlockEnvironment MoveTrace SYSTEM_ADDRESS loggedMove?)
open EthLib.Execution.Transactions (Transaction observeTransactionMoves)
open EthLib.Execution.Transactions (processTransaction_loggedMoves)

/-- The receipt records the transfers that take effect in order, including repeated transfers. -/
theorem applyTransaction_loggedMoves {fork : Fork}
    -- The fork uses transfer logs.
    (hfork : .glamsterdam ≤ fork)
    -- The block environment, the transaction index, the body outputs and the transaction.
    {env : BlockEnvironment fork} {index : Nat} {before after : BodyOutput fork} {tx : Transaction}
    -- The transaction enters the block, even if its message failed.
    (h : applyTransaction env index before tx = .ok after) :
    -- Take the run of this transaction, its receipt and its trace of value transfers.
    ∃ (run : ApplyTransactionRun env index before tx {}) (receipt : Receipt fork)
        (trace : MoveTrace),
      -- The run gives the returned body output.
      after = run.result ∧
      -- The receipt follows the receipts of the earlier transactions.
      after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
      -- The observer sees the same run, starting from the same block state.
      observeTransactionMoves env before.block run.included tx = .ok (run.out, trace) ∧
      -- The system address ends with nonce 0.
      ((run.out.state.getAccount SYSTEM_ADDRESS).nonce = 0 →
       -- It ends with no code.
       (run.out.state.getAccount SYSTEM_ADDRESS).codeHash = State.EMPTY_CODE_HASH →
       -- No creation started there, even one that reverted.
       SYSTEM_ADDRESS ∉ run.out.state.createdAccounts →
       -- The transfer logs give the observed moves, or none if the outer message failed.
       receipt.logs.filterMap loggedMove? = if run.out.error.isSome then [] else trace.moves) := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  obtain ⟨trace, seen, moves⟩ := processTransaction_loggedMoves hfork run.outOk
  exact ⟨run, _, trace, rfl, rfl, seen, moves⟩

end EthLib.Execution.Blocks
