-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Transactions.FrameSteps

/-!
# Transient storage at the start of a frame transaction

Two inputs that differ only in transient storage give the same error or projected result.

The projection clears transient storage from a successful result.

The receipts, gas settlement, logs and other state fields agree.

The frame boundary follows [EIP-8141, Cross-frame interactions][eip8141].

[eip8141]: https://eips.ethereum.org/EIPS/eip-8141#cross-frame-interactions
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Blocks EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions EthLib.Execution.State

private def clearRun (run : FrameRun) : FrameRun :=
  { run with state := { run.state with transientStorage := ∅ } }

private def clearCheckpoint (point : FrameCheckpoint) : FrameCheckpoint :=
  { point with run := clearRun point.run }

private def clearLoop (loop : FrameLoop) : FrameLoop :=
  { loop with
    run := clearRun loop.run
    batch := loop.batch.map clearCheckpoint
    prefixEnd := loop.prefixEnd.map clearCheckpoint }

private def openBatch (index : Nat) (batched : Bool) (loop : FrameLoop) : FrameLoop :=
  if batched ∧ loop.batch.isNone then
    { loop with batch := some ⟨index, loop.run⟩ }
  else loop

private def skipFrame (batched : Bool) (loop : FrameLoop) : FrameLoop :=
  let run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
  if batched then { loop with run } else { loop with run, batch := none, skip := false }

private theorem clearRollback (run : FrameRun) (point : FrameCheckpoint) :
    clearRun (run.rollback point) = (clearRun run).rollback (clearCheckpoint point) := rfl

private theorem clearOpen (index : Nat) (batched : Bool) (loop : FrameLoop) :
    clearLoop (openBatch index batched loop) = openBatch index batched (clearLoop loop) := by
  by_cases h : batched = true ∧ loop.batch.isNone = true
  · have hc : batched = true ∧ (clearLoop loop).batch.isNone = true := by
      simpa [clearLoop] using h
    rw [openBatch, openBatch, ite_eq_left h, ite_eq_left hc]
    rfl
  · have hc : ¬(batched = true ∧ (clearLoop loop).batch.isNone = true) := by
      simpa [clearLoop] using h
    rw [openBatch, openBatch, ite_eq_right h, ite_eq_right hc]

private theorem clearSkip (batched : Bool) (loop : FrameLoop) :
    clearLoop (skipFrame batched loop) = skipFrame batched (clearLoop loop) := by
  cases batched <;> rfl

private def finishBatch (batched : Bool) (failed : Prop) [Decidable failed] (loop : FrameLoop)
    (run : FrameRun) : FrameLoop :=
  let ends := loop.batch.isSome ∧ !batched
  let loop := { loop with run }
  match loop.batch with
  | some point =>
    if failed then
      if ends then { loop with run := run.rollback point, batch := none }
      else { loop with run := run.rollback point, skip := true }
    else if ends then { loop with batch := none } else loop
  | none => loop

private theorem clearFinishBatch (batched : Bool) (failed : Prop) [Decidable failed]
    (loop : FrameLoop) (run : FrameRun) :
    clearLoop (finishBatch batched failed loop run) =
      finishBatch batched failed (clearLoop loop) (clearRun run) := by
  cases loop with
  | mk prior batch skip prefixEnd =>
    cases batch <;> cases batched <;> by_cases hf : failed <;>
      simp only [finishBatch, hf, ite_false, ite_true] <;> rfl

private def finishPrefix (index : Nat) (loop : FrameLoop) : FrameLoop :=
  if loop.prefixEnd.isNone ∧ loop.run.st.payer.isSome then
    { loop with prefixEnd := some ⟨index + 1, loop.run⟩ } else loop

private theorem clearFinishPrefix (index : Nat) (loop : FrameLoop) :
    clearLoop (finishPrefix index loop) = finishPrefix index (clearLoop loop) := by
  cases loop with
  | mk run batch skip prefixEnd =>
    cases prefixEnd with
    | some point => rfl
    | none =>
      by_cases payer : run.st.payer.isSome = true
      · simp [clearLoop, clearRun, clearCheckpoint, finishPrefix, payer]
      · simp [clearLoop, clearRun, finishPrefix, payer]

private def assertResult (rest : List Frame) (point : Option FrameCheckpoint)
    (run : FrameRun) : FrameRun :=
  let run := match point with
    | some point => run.rollback point
    | none => run
  { run with receipts := run.receipts ++ rest.map fun _ => skippedReceipt }

private theorem clearAssert (rest : List Frame) (point : Option FrameCheckpoint) (run : FrameRun) :
    clearRun (assertResult rest point run) =
      assertResult rest (point.map clearCheckpoint) (clearRun run) := by
  cases point <;> rfl

private def dispatch (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (frame : Frame)
    (rest : List Frame) (index : Nat) (loop : FrameLoop)
    (next : FrameLoop → Except FrameExecError FrameRun) : Except FrameExecError FrameRun := do
  let batched := frame.flags.atomicBatch
  let loop := openBatch index batched loop
  if loop.skip then
    return ← next (skipFrame batched loop)
  if frame.mode = .sender ∧ !loop.run.st.senderApproved then
    throw (.invalid (.senderNotApproved index))
  let outcome ← (executeFrame fork blockEnv env gasPrice precompiles index frame
    (clearRun loop.run)).mapError .aborted
  let receipt := outcome.receipt
  if frame.mode = .proof ∧ receipt.status = .failure then throw (.invalid (.claimFailed index))
  if frame.mode = .verify ∧ receipt.status = .failure then throw (.invalid (.verifyFailed index))
  let run := outcome.run
  let run := { run with
    receipts := applyRefunds run.receipts run.st.refunds ++ [receipt]
    st := { run.st with refunds := ∅ }
    journal := { run.journal with refund := run.journal.refund + outcome.refund } }
  if frame.mode = .assert ∧ receipt.status = .failure then
    return assertResult rest loop.prefixEnd run
  let loop := finishBatch batched (receipt.status = .failure) loop run
  next (finishPrefix index loop)

private theorem runFrames_dispatch (fork : Fork) (blockEnv : BlockEnvironment fork)
    (env : FrameTxEnv) (gasPrice : Nat) (precompiles : Address → Option Address)
    (frame : Frame) (rest : List Frame) (index : Nat) (loop : FrameLoop) :
    runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      dispatch fork blockEnv env gasPrice precompiles frame rest index loop
        (runFrames fork blockEnv env gasPrice precompiles rest (index + 1)) := by
  rw [runFrames]
  rfl

private theorem runFrames_clear_rel (fork : Fork) (blockEnv : BlockEnvironment fork)
    (env : FrameTxEnv) (gasPrice : Nat) (precompiles : Address → Option Address) :
    ∀ (frames : List Frame) (index : Nat) (left right : FrameLoop),
      clearLoop left = clearLoop right →
      (runFrames fork blockEnv env gasPrice precompiles frames index left).map clearRun =
        (runFrames fork blockEnv env gasPrice precompiles frames index right).map clearRun := by
  intro frames
  induction frames with
  | nil =>
    intro index left right hSame
    exact congrArg Except.ok (congrArg FrameLoop.run hSame)
  | cons frame rest ih =>
    intro index left right hSame
    rw [runFrames_dispatch, runFrames_dispatch]
    unfold dispatch
    dsimp only
    generalize hLeft : openBatch index frame.flags.atomicBatch left = l
    generalize hRight : openBatch index frame.flags.atomicBatch right = r
    have hOpened : clearLoop l = clearLoop r := by
      rw [← hLeft, ← hRight, clearOpen, clearOpen, hSame]
    have hRun : clearRun l.run = clearRun r.run := congrArg FrameLoop.run hOpened
    have hSkip := congrArg FrameLoop.skip hOpened
    change l.skip = r.skip at hSkip
    have hSender := congrArg (fun run : FrameRun => run.st.senderApproved) hRun
    change l.run.st.senderApproved = r.run.st.senderApproved at hSender
    by_cases hsk : r.skip = true
    · have hsk' : l.skip = true := hSkip.trans hsk
      simp only [ite_eq_left hsk, ite_eq_left hsk']
      have h := ih (index + 1) (skipFrame frame.flags.atomicBatch l)
        (skipFrame frame.flags.atomicBatch r) (by rw [clearSkip, clearSkip, hOpened])
      exact h
    · have hsk' : ¬ l.skip = true := by simpa [hSkip] using hsk
      simp only [ite_eq_right hsk, ite_eq_right hsk', hSender, hRun]
      by_cases sender : frame.mode = .sender ∧ (!r.run.st.senderApproved) = true
      · rw [ite_eq_left sender, ite_eq_left sender]
        rfl
      · rw [ite_eq_right sender, ite_eq_right sender]
        cases hExec : (executeFrame fork blockEnv env gasPrice precompiles index frame
          (clearRun r.run)).mapError FrameExecError.aborted with
        | error error =>
          simp only [bind, Except.bind]
        | ok outcome =>
          simp only [bind, Except.bind]
          by_cases proofFail : frame.mode = .proof ∧ outcome.receipt.status = .failure
          · rw [ite_eq_left proofFail, ite_eq_left proofFail]
            rfl
          · rw [ite_eq_right proofFail, ite_eq_right proofFail]
            by_cases verifyFail : frame.mode = .verify ∧ outcome.receipt.status = .failure
            · rw [ite_eq_left verifyFail, ite_eq_left verifyFail]
              rfl
            · rw [ite_eq_right verifyFail, ite_eq_right verifyFail]
              by_cases assertFail : frame.mode = .assert ∧ outcome.receipt.status = .failure
              · rw [ite_eq_left assertFail, ite_eq_left assertFail]
                change Except.ok (clearRun (assertResult rest l.prefixEnd _)) =
                  Except.ok (clearRun (assertResult rest r.prefixEnd _))
                rw [clearAssert, clearAssert]
                have hPrefix := congrArg FrameLoop.prefixEnd hOpened
                change l.prefixEnd.map clearCheckpoint = r.prefixEnd.map clearCheckpoint at hPrefix
                rw [hPrefix]
              · rw [ite_eq_right assertFail, ite_eq_right assertFail]
                apply ih
                rw [clearFinishPrefix, clearFinishPrefix,
                  clearFinishBatch, clearFinishBatch, hOpened]

/-- Compare two frame loop runs whose inputs differ only in transient storage.

They give the same error or the same run after erasing the result's transient storage. -/
theorem runFrames_start_transient_noninterference {fork : Fork}
    (blockEnv : BlockEnvironment fork) (env : FrameTxEnv) (gasPrice : Nat)
    (precompiles : Address → Option Address) (frames : List Frame) (index : Nat)
    (left right : TransactionState)
    (same : { left with transientStorage := ∅ } = { right with transientStorage := ∅ }) :
    (runFrames fork blockEnv env gasPrice precompiles frames index
      (.start env.tx left)).map (fun run =>
        { run with state := { run.state with transientStorage := ∅ } }) =
    (runFrames fork blockEnv env gasPrice precompiles frames index
      (.start env.tx right)).map (fun run =>
        { run with state := { run.state with transientStorage := ∅ } }) := by
  apply runFrames_clear_rel
  unfold FrameLoop.start clearLoop clearRun
  simp only [same]

private def clearState (state : TransactionState) : TransactionState :=
  { state with transientStorage := ∅ }

private theorem clearModifyState (fork : Fork) (state : TransactionState)
    (address : Address) (update : Account → Except StateError Account) :
    (state.modifyState fork address update).map clearState =
      (clearState state).modifyState fork address update := by
  unfold TransactionState.modifyState
  dsimp only
  have hAccount : ((clearState state).recordAccountRead address).getAccount address =
      (state.recordAccountRead address).getAccount address := rfl
  rw [hAccount]
  cases hUpdate : update ((state.recordAccountRead address).getAccount address) with
  | error reason => rfl
  | ok account =>
    let original := (state.recordAccountRead address).setAccount address (some account)
    let cleared := ((clearState state).recordAccountRead address).setAccount address (some account)
    have hEmpty : cleared.accountExistsAndIsEmpty address =
        original.accountExistsAndIsEmpty address := rfl
    change Except.map clearState (if fork ≥ .paris && original.accountExistsAndIsEmpty address then
        .ok (original.destroyAccount address) else .ok original) =
      (if fork ≥ .paris && cleared.accountExistsAndIsEmpty address then
        .ok (cleared.destroyAccount address) else .ok cleared)
    rw [hEmpty]
    split <;> rfl

private theorem paymentReplay_clear (fork : Fork) {left right : TransactionState}
    (same : clearState left = clearState right) (address : Address) (amount : U256) :
    (left.createEther fork address amount).map clearState =
      (right.createEther fork address amount).map clearState := by
  unfold TransactionState.createEther
  rw [clearModifyState, clearModifyState, same]

private theorem clearAccountPreservingBalance (fork : Fork) (state : TransactionState)
    (address : Address) :
    (state.clearAccountPreservingBalance fork address).map clearState =
      (clearState state).clearAccountPreservingBalance fork address := by
  unfold TransactionState.clearAccountPreservingBalance
  exact clearModifyState fork (state.destroyStorage address) address _

private theorem clearDeleteMarked (fork : Fork) (state : TransactionState)
    (marked : Std.ExtTreeSet Address) :
    (deleteMarkedAccounts fork state marked).map clearState =
      deleteMarkedAccounts fork (clearState state) marked := by
  unfold deleteMarkedAccounts
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList, Std.ExtTreeSet.foldlM_eq_foldlM_toList]
  generalize marked.toList = addresses
  induction addresses generalizing state with
  | nil => rfl
  | cons address rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    by_cases h : .glamsterdam ≤ fork
    · simp only [ite_eq_left h]
      rw [← clearAccountPreservingBalance]
      cases state.clearAccountPreservingBalance fork address with
      | error error => rfl
      | ok next =>
        simpa [ite_eq_left h, Except.map, Except.bind, Except.pure, Bind.bind, Pure.pure]
          using ih next
    · simp only [ite_eq_right h]
      have hClear : clearState (state.destroyAccount address) =
          (clearState state).destroyAccount address := rfl
      simpa [ite_eq_right h, Except.map, Except.bind, Except.pure, Bind.bind, Pure.pure, hClear]
        using ih (state.destroyAccount address)

private theorem deleteMarkedReplay_clear (fork : Fork) {left right : TransactionState}
    (same : clearState left = clearState right) (marked : Std.ExtTreeSet Address) :
    (deleteMarkedAccounts fork left marked).map clearState =
      (deleteMarkedAccounts fork right marked).map clearState := by
  rw [clearDeleteMarked, clearDeleteMarked, same]

private theorem same_bind {ε A C B D : Type} (project : A → C) (out : B → D)
    {left right : Except ε A} {leftNext rightNext : A → Except ε B}
    (same : left.map project = right.map project)
    (steps : ∀ a b, project a = project b →
      (leftNext a).map out = (rightNext b).map out) :
    (left.bind leftNext).map out = (right.bind rightNext).map out := by
  cases left <;> cases right
  · cases same
    rfl
  · cases same
  · cases same
  · exact steps _ _ (Except.ok.inj same)

private theorem same_error_map {ε δ A C : Type} (project : A → C) (errorMap : ε → δ)
    {left right : Except ε A} (same : left.map project = right.map project) :
    (left.mapError errorMap).map project = (right.mapError errorMap).map project := by
  cases left <;> cases right
  · cases same
    rfl
  · cases same
  · cases same
  · exact congrArg Except.ok (Except.ok.inj same)

private def settleRun (fork : Fork) (blockEnv : BlockEnvironment fork)
    (validation : FrameValidation) (env : FrameTxEnv) (baseFee blobBaseFee : Nat)
    (run : FrameRun) : Except FrameExecError FrameTxOutput := do
  let tx := env.tx
  let some payer := run.st.payer | throw (.invalid .noPayer)
  let pairs := tx.frames.zip run.receipts
  let unused := (pairs.map fun (f, r) =>
    (f.limits.execution.toNat - r.gasUsed.execution) + (f.limits.state.toNat - r.gasUsed.state)).sum
  let stateGas := (run.receipts.map (·.gasUsed.state)).sum
  let settlement := settleFrameGas env.standardGasLimit validation.intrinsic.calldataFloor unused
    run.journal.refund.toNat stateGas
  let split := frameDisbursement tx env.maxCost settlement.gasUsed baseFee blobBaseFee
  let state ← (run.state.createEther fork payer (BitVec.ofNat 256 split.payerRefund)).mapError
    (.aborted ∘ .state)
  let state ← (state.createEther fork blockEnv.coinbase
    (BitVec.ofNat 256 split.priorityFee)).mapError (.aborted ∘ .state)
  let state ← (deleteMarkedAccounts fork state run.journal.marked).mapError (.aborted ∘ .state)
  return ⟨state, payer, run.receipts, settlement, (run.receipts.map (·.logs)).flatten⟩

private def clearOutput (output : FrameTxOutput) : FrameTxOutput :=
  { output with state := clearState output.state }

private theorem settleRun_rel (fork : Fork) (blockEnv : BlockEnvironment fork)
    (validation : FrameValidation) (env : FrameTxEnv) (baseFee blobBaseFee : Nat)
    {left right : FrameRun} (same : clearRun left = clearRun right) :
    (settleRun fork blockEnv validation env baseFee blobBaseFee left).map clearOutput =
      (settleRun fork blockEnv validation env baseFee blobBaseFee right).map clearOutput := by
  have hPayer := congrArg (fun r : FrameRun => r.st.payer) same
  have hReceipts := congrArg FrameRun.receipts same
  have hRefund := congrArg (fun r : FrameRun => r.journal.refund) same
  have hMarked := congrArg (fun r : FrameRun => r.journal.marked) same
  have hState := congrArg FrameRun.state same
  change left.st.payer = right.st.payer at hPayer
  change left.receipts = right.receipts at hReceipts
  change left.journal.refund = right.journal.refund at hRefund
  change left.journal.marked = right.journal.marked at hMarked
  change clearState left.state = clearState right.state at hState
  unfold settleRun
  dsimp only
  rw [hPayer, hReceipts, hRefund, hMarked]
  cases hP : right.st.payer with
  | none => rfl
  | some payer =>
    apply same_bind clearState clearOutput
    · exact same_error_map clearState _ (paymentReplay_clear fork hState _ _)
    · intro a b hab
      apply same_bind clearState clearOutput
      · exact same_error_map clearState _ (paymentReplay_clear fork hab _ _)
      · intro paid paid' hPaid
        apply same_bind clearState clearOutput
        · exact same_error_map clearState _
            (deleteMarkedReplay_clear fork hPaid right.journal.marked)
        · intro state state' hClear
          change Except.ok (FrameTxOutput.mk (clearState state) payer right.receipts _ _) =
            Except.ok (FrameTxOutput.mk (clearState state') payer right.receipts _ _)
          rw [hClear]

/-- Inputs that differ only in transient storage give the same error or projected result.

The frame loop clears transient storage before a frame runs.

Clearing it also commutes with the fee credits and the deletion of marked accounts. -/
theorem processFrameTransaction_transient_noninterference {fork : Fork}
    (blockEnv : BlockEnvironment fork) (validation : FrameValidation) (env : FrameTxEnv)
    (fees : FrameFees) (baseFee blobBaseFee : Nat) (precompiles : Address → Option Address)
    (left right : TransactionState)
    (same : { left with transientStorage := ∅ } = { right with transientStorage := ∅ }) :
    (processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee left
      precompiles).map (fun output =>
        { output with state := { output.state with transientStorage := ∅ } }) =
    (processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee right
      precompiles).map (fun output =>
        { output with state := { output.state with transientStorage := ∅ } }) := by
  change ((runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
      (.start env.tx left)).bind (settleRun fork blockEnv validation env baseFee blobBaseFee)).map
      clearOutput =
    ((runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
      (.start env.tx right)).bind (settleRun fork blockEnv validation env baseFee blobBaseFee)).map
      clearOutput
  apply same_bind clearRun clearOutput
  · exact runFrames_start_transient_noninterference blockEnv env fees.gasPrice precompiles
      env.tx.frames 0 left right same
  · intro l r hl
    exact settleRun_rel fork blockEnv validation env baseFee blobBaseFee hl

end EthLib.Execution.Transactions
