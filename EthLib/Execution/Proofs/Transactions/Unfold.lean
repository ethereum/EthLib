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

/-- The message of a transaction with no observer unfolds to its run in the monad of errors. -/
theorem processMessageCall_unfold
    -- Take a lawful gas meter, the chain, the message, its states and the authorizations.
    {fork : Fork} [LawfulGasMeter Meter] (chainId : Nat)
    (message : Message fork) (state : TransactionState) (substate : Substate)
    (auths : List Authorization) (paidWrites : Std.ExtTreeSet Address) :
    -- The message first prepares its first frame.
    processMessageCall (Meter := Meter) chainId message state substate auths paidWrites =
      match prepareFirstFrame (Meter := Meter) chainId message state substate auths
          paidWrites with
      -- A halt there fails if it aborts, and otherwise keeps the state with the reads it made.
      | .error (e, read) =>
        if e.aborts then .error e else .ok (.ofHalt (state.withReadsOf read) message.reservoir e)
      | .ok first =>
        match message.target with
        -- A creation runs its first frame, with no refund.
        | none => do
          let ⟨evm, _⟩ ← processCreateMessage fork first.message first.state first.substate
            first.meter first.held
          return .ofFrame evm 0 evm.substate.touchedAccounts
        -- A call runs its first frame, with the refund of the authorizations.
        | some target => do
          let ⟨evm, _⟩ ← processMessage fork first.message first.state first.substate
            first.meter first.held
          let touched := evm.substate.touchedAccounts
          -- From Spurious Dragon and before Paris, an existing empty recipient counts as touched.
          let touched := if fork ≥ .spuriousDragon ∧ fork < .paris ∧
            evm.state.accountExistsAndIsEmpty target then touched.insert target else touched
          return .ofFrame evm first.refund touched := by
  rw [processMessageCall, processMessageCallWith]
  rcases prepareFirstFrame (Meter := Meter) chainId message state substate auths paidWrites
    with ⟨e, read⟩ | first
  · rfl
  · cases message.target <;> rfl

/-- A transaction with no observer unfolds to its run in the monad of errors. -/
theorem runTransaction_unfold
    -- Take a lawful gas meter, the block, what the inclusion check gives and the transaction.
    {fork : Fork} [LawfulGasMeter Meter]
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    -- Take the precompile of each code address, and the rules that a simulation lifts.
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    -- The run starts from the block state, with the sender that inclusion gives.
    runTransaction Meter env block included tx precompiles lifted = (do
      let state := TransactionState.ofBlock block
      let sender := included.sender
      -- It finds the target, then the sender buys the gas.
      let target ← messageTarget sender (state.getAccount sender).nonce tx
      let state ← (buyGas env state sender tx lifted).mapError .state
      -- It builds the message of the transaction, with its execution gas.
      let txEnv : TransactionEnvironment fork :=
        { origin := sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes, precompiles }
      let gas := allocateGas fork tx included.intrinsicGas lifted
      let message ← transactionMessage env txEnv sender target gas.execution tx
      -- It runs the message, with the reservoir of state gas.
      let output ← processMessageCall (Meter := Meter) env.chainId.toNat
        { message with reservoir := gas.reservoir } state
        (startSubstate fork env.coinbase sender target tx) tx.authorizations
        (paidWrites sender target tx)
      -- It counts the gas left, the gas of the block and the gas used before the refund.
      let gasLeft := output.gasLeft + output.reservoir
      let blockGas := transactionBlockGas fork sender tx gasLeft output.refund output.stateGasUsed
      let gasBeforeRefund := gasUsed fork sender tx gasLeft 0
      -- It settles the gas, then deletes the accounts to delete.
      let (state, gasUsed) ←
        (settleGas env output.state sender tx gasLeft output.refund lifted).mapError .state
      let state ← (deleteAccounts fork state output).mapError .state
      -- It returns the state, the gas counts, the logs, the error, the output and the refund.
      return { state
               gasUsed
               blockGas
               logs := output.logs
               simulatedLogs := output.simulatedLogs
               error := output.error
               messageOutput := output.output
               gasBeforeRefund
               refund := refundOf fork (tx.gas.toNat - gasLeft) output.refund }) := by
  rw [runTransaction, runTransactionWith]
  simp only [liftExcept_except]
  rfl

/-- A transaction with no observer unfolds to its run at the meter of its fork. -/
theorem processTransaction_unfold
    -- Take the block, what the inclusion check gives and the transaction.
    {fork : Fork} (env : BlockEnvironment fork)
    (block : BlockState) (included : Included) (tx : Transaction)
    -- Take the precompile of each code address, and the rules that a simulation lifts.
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    -- From Hegotá the transaction fails, since that fork is not yet specified.
    processTransaction env block included tx precompiles lifted =
      if .hegota ≤ fork then .error (.forkNotYetSpecified fork)
      -- From Glamsterdam it runs with the gas meter of state gas.
      else if fork ≥ .glamsterdam then
        runTransaction StateGasMeter env block included tx precompiles lifted
      -- Before Glamsterdam it runs with the plain gas meter, a count of gas.
      else runTransaction Nat env block included tx precompiles lifted := by
  rfl

/-! ## The first message of a transaction

The first message of a transaction splits on whether the transaction has a recipient.

Only the data and the code are conditional: the target and the code address are the recipient. -/

/-- The first message of a transaction is one record, for a call and a creation alike. -/
theorem transactionMessage_eq
    -- Take the block, the transaction and its environment, the sender, the target and the gas.
    {fork : Fork} {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} :
    -- The message comes from the sender, with the recipient of the transaction as its target.
    transactionMessage env txEnv sender target gas tx =
      .ok { blockEnv := env, txEnv, caller := sender, target := tx.to, currentTarget := target,
            -- It carries the value, and the data of the transaction as calldata only for a call.
            gas, value := tx.value, calldata := if tx.to.isSome then tx.data else .empty,
            -- It runs the data of the transaction as code only for a creation, at depth 0.
            codeAddress := tx.to, code := if tx.to.isSome then .empty else tx.data, depth := 0,
            -- It moves its value, is not static and keeps the precompiles.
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
theorem ofFrame_of_error {fork : Fork} {evm : Evm fork Meter}
    -- The frame failed.
    (failed : evm.error.isSome = true)
    (refund : Nat) (touched : Std.ExtTreeSet Address) :
    -- Its output has the earlier refund, no logs, no accounts to delete or touched, and the error.
    CallOutput.ofFrame evm refund touched =
      { state := evm.state
        gasLeft := GasMeter.gasLeft evm.gas
        reservoir := GasMeter.reservoir evm.gas
        refund
        logs := #[]
        simulatedLogs := #[]
        accountsToDelete := ∅
        touchedAccounts := ∅
        error := evm.error
        output := evm.output
        stateGasUsed := GasMeter.stateGasUsed evm.gas } := by
  simp only [CallOutput.ofFrame, failed, ↓reduceIte]

/-- The output of a frame that succeeds adds its refund counter, cut at zero, and keeps its logs.

It also keeps its accounts to delete, and takes the given touched accounts. -/
theorem ofFrame_of_ok {fork : Fork} {evm : Evm fork Meter}
    -- The frame succeeded.
    (ok : evm.error = none)
    (refund : Nat) (touched : Std.ExtTreeSet Address) :
    -- Its output adds the refund counter, keeps logs and accounts to delete, and takes `touched`.
    CallOutput.ofFrame evm refund touched =
      { state := evm.state
        gasLeft := GasMeter.gasLeft evm.gas
        reservoir := GasMeter.reservoir evm.gas
        refund := refund + evm.substate.refundCounter.toNat
        logs := evm.substate.logs
        simulatedLogs := evm.substate.simulatedLogs
        accountsToDelete := evm.substate.accountsToDelete
        touchedAccounts := touched
        error := none
        output := evm.output
        stateGasUsed := GasMeter.stateGasUsed evm.gas } := by
  simp only [CallOutput.ofFrame, ok, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

end EthLib.Execution.Transactions
