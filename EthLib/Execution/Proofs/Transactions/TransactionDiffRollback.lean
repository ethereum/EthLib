module

public import EthLib.Execution.Evm.TransactionDiff
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: event index stability across rollback and replay

A batch rollback keeps the receipt indices of rolled-back frames while discarding their logs.

The events of replayed receipts begin immediately after the checkpoint events in the diff.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Blocks

/-- Rolling back a receipt discards all of its logs. -/
private theorem unrolled_no_logs (receipt : FrameReceipt) :
    (FrameReceipt.unrolled receipt).logs = [] := rfl

/-- Flattening the logs of unrolled receipts yields the empty list. -/
private theorem unrolled_logs_empty (receipts : List FrameReceipt) :
    ((receipts.map FrameReceipt.unrolled).map FrameReceipt.logs).flatten = [] := by
  induction receipts with
  | nil => rfl
  | cons receipt rest ih =>
    simp only [List.map_cons, List.flatten_cons, unrolled_no_logs, List.nil_append, ih]

/-- After rollback and replay, event counts and data read from checkpoint then replayed events. -/
theorem eventData_after_rollback_and_replay
    (run : FrameRun) (checkpoint : FrameCheckpoint) (replayed : List FrameReceipt)
    (index start size : U256) :
    let reverted := run.rollback checkpoint
    let saved := (checkpoint.run.receipts.map FrameReceipt.logs).flatten
    let newEvents := (replayed.map FrameReceipt.logs).flatten
    let diff := transactionDiff reverted.state (reverted.receipts ++ replayed)
    diff.trace 0 none (BitVec.ofNat 256 17) 0 =
        some (BitVec.ofNat 256 (saved.length + newEvents.length)) ∧
      diff.eventData index start size =
        (if index.toNat < saved.length then saved[index.toNat]?
         else newEvents[index.toNat - saved.length]?).bind fun event =>
            if start.toNat + size.toNat ≤ event.data.size then
              some (event.data.extract start.toNat (start.toNat + size.toNat))
            else none := by
  have events : (transactionDiff (run.rollback checkpoint).state
      ((run.rollback checkpoint).receipts ++ replayed)).events =
      (checkpoint.run.receipts.map FrameReceipt.logs).flatten ++
        (replayed.map FrameReceipt.logs).flatten := by
    change (((checkpoint.run.receipts ++
      (run.receipts.drop checkpoint.first).map FrameReceipt.unrolled) ++
      replayed).map FrameReceipt.logs).flatten = _
    simp only [List.map_append, List.flatten_append, unrolled_logs_empty, List.append_nil]
  dsimp only
  constructor
  · change (some (BitVec.ofNat 256 ((transactionDiff (run.rollback checkpoint).state
      ((run.rollback checkpoint).receipts ++ replayed)).events.length))) = _
    rw [events, List.length_append]
  · unfold TransactionDiff.eventData
    rw [events, List.getElem?_append]
    rfl

end EthLib.Execution.Transactions
