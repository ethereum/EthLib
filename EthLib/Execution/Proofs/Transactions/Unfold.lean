module

public import EthLib.Execution.Transactions.Process

/-!
# Proofs: the runs of a transaction with no observer

The message of a transaction, its run and its run at a fork take an observer of the run.

With no observer, in the monad of errors, each one unfolds to a body with no lifts.

Proofs that read that body rewrite with these equations.

It also states the first message of a transaction, and reads the fields of the output of a frame.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

variable {Meter : Type} [GasMeter Meter]

omit [GasMeter Meter] in
/-- Lifting a result into the monad of errors leaves it unchanged. -/
theorem liftExcept_except {ε α : Type} (x : Except ε α) :
    (liftExcept x : Except ε α) = x := by
  cases x <;> rfl

/-- The message of a transaction with no observer unfolds to its run in the monad of errors.

It prepares the first frame, then runs a creation or a call. -/
theorem processMessageCall_unfold {fork : Fork} [LawfulGasMeter Meter] (chainId : Nat)
    (message : Message fork) (state : TransactionState) (substate : Substate)
    (auths : List Authorization) (paidWrites : Std.ExtTreeSet Address) :
    processMessageCall (Meter := Meter) chainId message state substate auths paidWrites =
      match prepareFirstFrame (Meter := Meter) chainId message state substate auths
          paidWrites with
      | .error (e, read) =>
        if e.aborts then .error e else .ok (.ofHalt (state.withReadsOf read) message.reservoir e)
      | .ok first =>
        match message.target with
        | none => do
          let ⟨evm, _⟩ ← processCreateMessage fork first.message first.state first.substate
            first.meter first.held
          return .ofFrame evm 0 evm.substate.touchedAccounts
        | some target => do
          let ⟨evm, _⟩ ← processMessage fork first.message first.state first.substate
            first.meter first.held
          let touched := evm.substate.touchedAccounts
          let touched := if fork ≥ .spuriousDragon ∧ fork < .paris ∧
            evm.state.accountExistsAndIsEmpty target then touched.insert target else touched
          return .ofFrame evm first.refund touched := by
  rw [processMessageCall, processMessageCallWith]
  rcases prepareFirstFrame (Meter := Meter) chainId message state substate auths paidWrites
    with ⟨e, read⟩ | first
  · rfl
  · cases message.target <;> rfl

/-- A transaction with no observer unfolds to its run in the monad of errors.

It buys the gas, runs its message, settles the gas and deletes the accounts. -/
theorem runTransaction_unfold {fork : Fork} [LawfulGasMeter Meter]
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    runTransaction Meter env block included tx precompiles lifted = (do
      let state := TransactionState.ofBlock block
      let sender := included.sender
      let target ← messageTarget sender (state.getAccount sender).nonce tx
      let state ← (buyGas env state sender tx lifted).mapError .state
      let txEnv : TransactionEnvironment fork :=
        { origin := sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes, precompiles }
      let gas := allocateGas fork tx included.intrinsicGas lifted
      let message ← transactionMessage env txEnv sender target gas.execution tx
      let output ← processMessageCall (Meter := Meter) env.chainId.toNat
        { message with reservoir := gas.reservoir } state
        (startSubstate fork env.coinbase sender target tx) tx.authorizations
        (paidWrites sender target tx)
      let gasLeft := output.gasLeft + output.reservoir
      let blockGas := transactionBlockGas fork sender tx gasLeft output.refund output.stateGasUsed
      let gasBeforeRefund := gasUsed fork sender tx gasLeft 0
      let (state, gasUsed) ←
        (settleGas env output.state sender tx gasLeft output.refund lifted).mapError .state
      let state ← (deleteAccounts fork state output).mapError .state
      return ⟨state, gasUsed, blockGas, output.logs, output.simulatedLogs, output.error,
        output.output, gasBeforeRefund,
        refundOf fork (tx.gas.toNat - gasLeft) output.refund⟩) := by
  rw [runTransaction, runTransactionWith]
  simp only [liftExcept_except]
  rfl

/-- A transaction with no observer unfolds to its run at the meter of its fork.

From Hegotá it fails. -/
theorem processTransaction_unfold {fork : Fork} (env : BlockEnvironment fork)
    (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    processTransaction env block included tx precompiles lifted =
      if .hegota ≤ fork then .error (.forkNotYetSpecified fork)
      else if fork ≥ .glamsterdam then
        runTransaction StateGasMeter env block included tx precompiles lifted
      else runTransaction Nat env block included tx precompiles lifted := by
  rfl

/-! ## The first message of a transaction

The first message of a transaction splits on whether the transaction has a recipient.

Only the data and the code are conditional: the target and the code address are the recipient. -/

/-- The first message of a transaction is one record, for a call and a creation alike. -/
theorem transactionMessage_eq {fork : Fork} {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} :
    transactionMessage env txEnv sender target gas tx =
      .ok { blockEnv := env, txEnv, caller := sender, target := tx.to, currentTarget := target,
            gas, value := tx.value, data := if tx.to.isSome then tx.data else .empty,
            codeAddress := tx.to, code := if tx.to.isSome then .empty else tx.data, depth := 0,
            shouldTransferValue := true, isStatic := false, disablePrecompiles := false } := by
  unfold transactionMessage
  cases tx.to <;> rfl

/-! ## The output of a frame

`CallOutput.ofFrame` splits on the error of the frame.

Most fields read the same either way. -/

/-- The output of a frame has the state of that frame. -/
theorem state_ofFrame {fork : Fork} {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter)
    (refund : Nat) (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).state = evm.state := by
  unfold CallOutput.ofFrame
  split <;> rfl

/-- The output of a frame has the execution gas left in that frame. -/
theorem gasLeft_ofFrame {fork : Fork} (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).gasLeft = GasMeter.gasLeft evm.gas := by
  unfold CallOutput.ofFrame
  split <;> rfl

/-- The output of a frame has the state gas left in the reservoir of that frame. -/
theorem reservoir_ofFrame {fork : Fork} (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).reservoir = GasMeter.reservoir evm.gas := by
  unfold CallOutput.ofFrame
  split <;> rfl

/-- The output of a frame has the net state gas that frame used. -/
theorem stateGasUsed_ofFrame {fork : Fork} (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).stateGasUsed = GasMeter.stateGasUsed evm.gas := by
  unfold CallOutput.ofFrame
  split <;> rfl

/-- The output of a frame has the error of that frame. -/
theorem error_ofFrame {fork : Fork} (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).error = evm.error := by
  unfold CallOutput.ofFrame
  split
  · rfl
  · rename_i fine
    exact (Option.not_isSome_iff_eq_none.mp (by simpa using fine)).symm

/-- The output of a frame that fails keeps only its state, gas, earlier refund, error and output.
-/
theorem ofFrame_of_error {fork : Fork} {evm : Evm fork Meter} (failed : evm.error.isSome = true)
    (refund : Nat) (touched : Std.ExtTreeSet Address) :
    CallOutput.ofFrame evm refund touched =
      ⟨evm.state, GasMeter.gasLeft evm.gas, GasMeter.reservoir evm.gas, refund, #[], #[], ∅, ∅,
        evm.error, evm.output, GasMeter.stateGasUsed evm.gas⟩ := by
  simp only [CallOutput.ofFrame, failed, ↓reduceIte]

/-- The output of a frame that succeeds adds its refund counter, cut at zero, and keeps its logs.

It also keeps its accounts to delete, and takes the given touched accounts. -/
theorem ofFrame_of_ok {fork : Fork} {evm : Evm fork Meter} (ok : evm.error = none)
    (refund : Nat) (touched : Std.ExtTreeSet Address) :
    CallOutput.ofFrame evm refund touched =
      ⟨evm.state, GasMeter.gasLeft evm.gas, GasMeter.reservoir evm.gas,
        refund + evm.substate.refundCounter.toNat, evm.substate.logs, evm.substate.simulatedLogs,
        evm.substate.accountsToDelete, touched, none, evm.output,
        GasMeter.stateGasUsed evm.gas⟩ := by
  simp only [CallOutput.ofFrame, ok, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

end EthLib.Execution.Transactions
