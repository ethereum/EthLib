module

public import EthLib.Execution.Evm.TransactionDiff
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: the events of the transaction diff across a rollback

A rollback discards the logs of the frames that it unrolls.

So the events of the receipts replayed after it follow the events from before the checkpoint.

Source: [EIP-7906][eip-7906] and [EIP-8141][eip-8141].

[eip-7906]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-7906.md#results-ordering
[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm

/-- Unrolled receipts carry no logs. -/
theorem flatten_logs_unrolled (receipts : List FrameReceipt) :
    ((receipts.map FrameReceipt.unrolled).map FrameReceipt.logs).flatten = [] := by
  induction receipts with
  | nil => rfl
  | cons receipt rest ih =>
    simp only [List.map_cons, List.flatten_cons, ih, List.append_nil]
    rfl

/-- A rollback keeps the logs from before the checkpoint, and only those. -/
theorem flatten_logs_rollback (run : FrameRun) (point : FrameCheckpoint) :
    ((run.rollback point).receipts.map FrameReceipt.logs).flatten =
      (point.run.receipts.map FrameReceipt.logs).flatten := by
  change ((point.run.receipts ++
    (run.receipts.drop point.first).map FrameReceipt.unrolled).map FrameReceipt.logs).flatten = _
  simp only [List.map_append, List.flatten_append, flatten_logs_unrolled, List.append_nil]

/-- After a rollback, the events are those from before the checkpoint, then the replayed ones. -/
theorem transactionDiff_events_rollback_append (state : State.TransactionState) (run : FrameRun)
    (point : FrameCheckpoint) (replayed : List FrameReceipt) :
    (transactionDiff state ((run.rollback point).receipts ++ replayed)).events =
      (point.run.receipts.map FrameReceipt.logs).flatten ++
        (replayed.map FrameReceipt.logs).flatten := by
  change (((run.rollback point).receipts ++ replayed).map FrameReceipt.logs).flatten = _
  rw [List.map_append, List.flatten_append, flatten_logs_rollback]

/-- After a rollback, `TXTRACE` counts the earlier events plus the replayed ones. -/
theorem trace_eventsCount_rollback_append (state : State.TransactionState) (run : FrameRun)
    (point : FrameCheckpoint) (replayed : List FrameReceipt) (maxCost : Nat)
    (payer : Option Address) :
    (transactionDiff state ((run.rollback point).receipts ++ replayed)).trace maxCost payer
        (BitVec.ofNat 256 0x11) 0 =
      some (BitVec.ofNat 256 ((point.run.receipts.map FrameReceipt.logs).flatten.length +
        (replayed.map FrameReceipt.logs).flatten.length)) := by
  change some (BitVec.ofNat 256
    (transactionDiff state ((run.rollback point).receipts ++ replayed)).events.length) = _
  rw [transactionDiff_events_rollback_append, List.length_append]

/-- After a rollback, `EVENTDATACOPY` reads the earlier events first, then the replayed ones. -/
theorem eventData_rollback_append (state : State.TransactionState) (run : FrameRun)
    (point : FrameCheckpoint) (replayed : List FrameReceipt) (index start size : U256) :
    let saved := (point.run.receipts.map FrameReceipt.logs).flatten
    let newEvents := (replayed.map FrameReceipt.logs).flatten
    (transactionDiff state ((run.rollback point).receipts ++ replayed)).eventData
        index start size =
      (if index.toNat < saved.length then saved[index.toNat]?
       else newEvents[index.toNat - saved.length]?).bind fun event =>
          if start.toNat + size.toNat ≤ event.data.size then
            some (event.data.extract start.toNat (start.toNat + size.toNat))
          else none := by
  unfold TransactionDiff.eventData
  rw [transactionDiff_events_rollback_append, List.getElem?_append]
  rfl

end EthLib.Execution.Transactions
