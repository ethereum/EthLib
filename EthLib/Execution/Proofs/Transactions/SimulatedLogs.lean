module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.SimulatedLogs
public import EthLib.Execution.Proofs.Evm.Call.SimulatedLogsErase
public import EthLib.Execution.Proofs.Transactions.Deletion

/-!
# Proofs: from Glamsterdam, a simulation reports the logs of each transaction

A transaction starts with no log in either list.

From Glamsterdam, its message then ends with equal lists.

A message that fails, or never runs, has no log in either list.

At every fork, the simulated logs that a message starts with change nothing else that it computes.

At every fork, the simulated logs of a transaction are its logs with logs from `0xee…ee` inserted.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Fork bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The first frame of a transaction keeps the simulated logs of the substate it is given.

Everything else that it computes does not read them. -/
private theorem prepareFirstFrame_simulatedLogs (logs : Array Blocks.Log) (chainId : Nat)
    (message : Message fork) (state : State.TransactionState) (substate : Substate)
    (auths : List Authorization) (paid : Std.ExtTreeSet Address) :
    prepareFirstFrame (Meter := Meter) chainId message state
        { substate with simulatedLogs := logs } auths paid =
      (fun first => { first with substate := { first.substate with simulatedLogs := logs } }) <$>
        prepareFirstFrame (Meter := Meter) chainId message state substate auths paid := by
  unfold prepareFirstFrame
  repeat' (first
    | rfl
    | refine congrArg (fun k => _ >>= k) (funext fun _ => ?_)
    | simp only [map_bind, map_pure]
    | split)

/-- Outputs read from two runs differ only in their simulated logs when the frames do. -/
private theorem erase_bind_output {bound : Nat}
    -- Take two runs, each a failure or a frame whose held gas is at most `bound`.
    (x y : Except EvmError { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ bound })
    -- `output` reads the output of a frame.
    (output : Evm fork Meter → CallOutput)
    -- The output reads the frame only outside its simulated logs.
    (reads : ∀ evm, { output evm with simulatedLogs := #[] } =
      { output evm.eraseSimulatedLogs with simulatedLogs := #[] })
    -- The two runs are equal once the simulated logs of their frames are erased.
    (h : (fun ended => ended.val.eraseSimulatedLogs) <$> x =
      (fun ended => ended.val.eraseSimulatedLogs) <$> y) :
    -- The outputs of the two runs are equal once their simulated logs are erased.
    (fun out => { out with simulatedLogs := #[] }) <$> (x >>= fun e => pure (output e.val)) =
      (fun out => { out with simulatedLogs := #[] }) <$> (y >>= fun e => pure (output e.val)) := by
  cases x <;> cases y <;> simp only [Functor.map, Except.map, Except.error.injEq,
    Except.ok.injEq, reduceCtorEq] at h ⊢
  · rw [h]
  · show Except.ok _ = Except.ok _
    rw [reads, h, ← reads]

/-- Two messages that differ only in the simulated logs they start with differ only in them. -/
theorem processMessageCall_eraseSimulatedLogs [LawfulGasMeter Meter]
    -- The simulated logs that the first message starts with.
    (logs : Array Blocks.Log)
    -- Take the chain, the message, its states, the authorizations and the paid first writes.
    (chainId : Nat) (message : Message fork) (state : State.TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address) :
    -- Both fail with the same error, or give the same output but for its simulated logs.
    (fun output => { output with simulatedLogs := #[] }) <$>
        processMessageCall (Meter := Meter) chainId message state
          { substate with simulatedLogs := logs } auths paid =
      (fun output => { output with simulatedLogs := #[] }) <$>
        processMessageCall (Meter := Meter) chainId message state substate auths paid := by
  rw [processMessageCall_unfold, processMessageCall_unfold, prepareFirstFrame_simulatedLogs]
  rcases prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rfl
  simp only [Base.map_ok]
  cases message.target with
  | none =>
    dsimp only
    refine erase_bind_output _ _ (fun evm => CallOutput.ofFrame evm 0 evm.substate.touchedAccounts)
      ?_
      (processCreateMessage_eraseSimulatedLogs logs first.message first.state first.substate
        first.meter first.held)
    intro evm
    unfold CallOutput.ofFrame Evm.eraseSimulatedLogs
    by_cases h : evm.error.isSome = true <;> simp [h]
  | some target =>
    dsimp only
    refine erase_bind_output _ _ (fun evm => CallOutput.ofFrame evm first.refund
      (if fork ≥ .spuriousDragon ∧ fork < .paris ∧ evm.state.accountExistsAndIsEmpty target then
        evm.substate.touchedAccounts.insert target
      else evm.substate.touchedAccounts)) ?_
      (processMessage_eraseSimulatedLogs logs first.message first.state first.substate
        first.meter first.held)
    intro evm
    unfold CallOutput.ofFrame Evm.eraseSimulatedLogs
    by_cases h : evm.error.isSome = true <;> simp [h]

/-- From Glamsterdam, a message call that starts with equal lists of logs ends with equal lists. -/
theorem simulatedLogs_processMessageCall [LawfulGasMeter Meter]
    -- The fork is Glamsterdam or later.
    (hfork : fork ≥ .glamsterdam)
    -- Take the chain, the message, its states, the authorizations and the paid first writes.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- Take the output of the message call.
    {output : CallOutput}
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The substate starts with simulated logs equal to its logs.
    (start : substate.simulatedLogs = substate.logs) :
    -- The output ends with simulated logs equal to its logs.
    output.simulatedLogs = output.logs := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  rename_i first hfirst
  have equal : first.substate.simulatedLogs = first.substate.logs := by
    obtain ⟨-, ⟨_, hs⟩, -⟩ := prepareFirstFrame_fields hfirst
    rw [hs]
    exact start
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    unfold CallOutput.ofFrame
    split
    · rfl
    · exact simulatedLogs_processCreateMessage hfork hrun equal
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    unfold CallOutput.ofFrame
    split
    · rfl
    · exact simulatedLogs_processMessage hfork hrun equal

/-- From Glamsterdam, a run of a transaction reports the logs of the transaction. -/
private theorem simulatedLogs_runTransaction [LawfulGasMeter Meter]
    (hfork : fork ≥ .glamsterdam) {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {precompiles : Address → Option Address}
    {lifted : LiftedRules} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx precompiles lifted = .ok out) :
    out.simulatedLogs = out.logs := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, hcall, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact simulatedLogs_processMessageCall hfork hcall rfl

/-- From Glamsterdam, a simulation reports the logs of a transaction and nothing more. -/
theorem simulatedLogs_processTransaction (hfork : fork ≥ .glamsterdam)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    (h : processTransaction env block included tx precompiles lifted = .ok out) :
    out.simulatedLogs = out.logs := by
  rw [processTransaction_unfold, ite_eq_left hfork] at h
  exact simulatedLogs_runTransaction hfork h

/-! ## At every fork, the simulated logs extend the logs -/

/-- At every fork, a message call whose simulated logs extend its logs ends with an extension. -/
theorem simulatedLogsExtend_processMessageCall [LawfulGasMeter Meter]
    -- Take the chain, the message, its states, the authorizations and the paid first writes.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- Take the output of the message call.
    {output : CallOutput}
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The simulated logs of the substate extend its logs.
    (start : SimulatedLogsExtend substate.simulatedLogs.toList substate.logs.toList) :
    -- The simulated logs of the output extend its logs.
    SimulatedLogsExtend output.simulatedLogs.toList output.logs.toList := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      exact .refl _
  rename_i first hfirst
  have extends_ : SimulatedLogsExtend first.substate.simulatedLogs.toList
      first.substate.logs.toList := by
    obtain ⟨-, ⟨_, hs⟩, -⟩ := prepareFirstFrame_fields hfirst
    rw [hs]
    exact start
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    unfold CallOutput.ofFrame
    split
    · exact .refl _
    · exact simulatedLogsExtend_processCreateMessage hrun extends_
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    unfold CallOutput.ofFrame
    split
    · exact .refl _
    · exact simulatedLogsExtend_processMessage hrun extends_

/-- At every fork, the simulated logs of a run of a transaction extend its logs. -/
private theorem simulatedLogsExtend_runTransaction [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx precompiles lifted = .ok out) :
    SimulatedLogsExtend out.simulatedLogs.toList out.logs.toList := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, hcall, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact simulatedLogsExtend_processMessageCall hcall (.refl _)

/-- At every fork, a simulation reports the logs of a transaction, with logs of moves inserted.

The inserted logs come from `SIMULATED_TRANSFER_ADDRESS`, and the logs keep their order. -/
theorem simulatedLogsExtend_processTransaction
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    -- The transaction gives `out`.
    (h : processTransaction env block included tx precompiles lifted = .ok out) :
    -- The simulated logs of `out` extend its logs.
    SimulatedLogsExtend out.simulatedLogs.toList out.logs.toList := by
  rw [processTransaction_unfold] at h
  split at h
  · exact simulatedLogsExtend_runTransaction h
  · exact simulatedLogsExtend_runTransaction h

end EthLib.Execution.Transactions
