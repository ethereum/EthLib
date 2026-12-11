module

public import EthLib.Execution.Proofs.Evm.TransactionDiff
public import EthLib.Execution.Proofs.Transactions.TransactionDiffRollback

/-!
# Proofs: the transaction diff across the frames of a transaction

The diff is empty before any frame runs.

A rollback to a checkpoint in the same block gives back the diff at the checkpoint.

The frames that a rollback unrolls add no state gas to the receipts.

The refills of state gas leave the diff as it is.

Source: [EIP-7906][eip-7906] and [EIP-8141][eip-8141].

[eip-7906]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-7906.md#state-difference-semantics
[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-- A state with no writes, with no receipts, gives the empty diff. -/
theorem transactionDiff_nil {state : TransactionState} (haccount : state.accountWrites = ∅)
    (hstorage : state.storageWrites = ∅) :
    transactionDiff state [] = ⟨[], [], [], [], []⟩ := by
  unfold transactionDiff
  rw [Std.ExtTreeMap.toList_eq_nil_iff.mpr haccount,
    Std.ExtTreeMap.toList_eq_nil_iff.mpr hstorage]
  rfl

/-- The frame loop starts with the empty diff, when its start state has no writes. -/
theorem transactionDiff_frameLoop_start (tx : FrameTransaction) {state : TransactionState}
    (haccount : state.accountWrites = ∅) (hstorage : state.storageWrites = ∅) :
    transactionDiff (FrameLoop.start tx state).run.state (FrameLoop.start tx state).run.receipts =
      ⟨[], [], [], [], []⟩ :=
  transactionDiff_nil haccount hstorage

/-- A rollback to a checkpoint in the same block gives back the diff at the checkpoint.

The caller shows that the checkpoint and the run have one block. -/
theorem transactionDiff_rollback (run : FrameRun) (point : FrameCheckpoint)
    (hparent : run.state.parent = point.run.state.parent) :
    transactionDiff (run.rollback point).state (run.rollback point).receipts =
      transactionDiff point.run.state point.run.receipts := by
  rw [transactionDiff_congr_of_eq (s1 := (run.rollback point).state) (s2 := point.run.state)
    hparent rfl rfl]
  unfold transactionDiff
  dsimp only
  rw [flatten_logs_rollback]

private theorem sum_stateGas_unrolled (receipts : List FrameReceipt) :
    ((receipts.map FrameReceipt.unrolled).map fun r => r.gasUsed.state).sum = 0 := by
  induction receipts with
  | nil => rfl
  | cons _ rest ih =>
    change 0 + ((rest.map FrameReceipt.unrolled).map fun r => r.gasUsed.state).sum = 0
    rw [Nat.zero_add]
    exact ih

/-- The rolled-back frames add no state gas to the receipts. -/
theorem sum_stateGas_rollback (run : FrameRun) (point : FrameCheckpoint) :
    ((run.rollback point).receipts.map fun r => r.gasUsed.state).sum =
      (point.run.receipts.map fun r => r.gasUsed.state).sum := by
  change ((point.run.receipts ++
    (run.receipts.drop point.first).map FrameReceipt.unrolled).map
      fun r => r.gasUsed.state).sum = _
  rw [List.map_append, List.sum_append, sum_stateGas_unrolled, Nat.add_zero]

/-- The refills of state gas keep the logs of the receipts. -/
theorem map_logs_applyRefunds (receipts : List FrameReceipt) (refunds : Std.ExtTreeMap Nat Nat) :
    (applyRefunds receipts refunds).map FrameReceipt.logs = receipts.map FrameReceipt.logs := by
  apply List.ext_getElem
  · simp only [applyRefunds, List.length_map, List.length_mapIdx]
  · intro i _ _
    simp only [applyRefunds, List.getElem_map, List.getElem_mapIdx]

/-- The refills of state gas leave the diff as it is. -/
theorem transactionDiff_applyRefunds (state : TransactionState) (receipts : List FrameReceipt)
    (refunds : Std.ExtTreeMap Nat Nat) :
    transactionDiff state (applyRefunds receipts refunds) = transactionDiff state receipts := by
  unfold transactionDiff
  dsimp only
  rw [map_logs_applyRefunds]

end EthLib.Execution.Transactions
