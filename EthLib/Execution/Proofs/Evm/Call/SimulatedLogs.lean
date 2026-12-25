module

public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Evm.Call.TransferLog

/-!
# Proofs: a message keeps both lists of logs related

A frame keeps two lists of logs: its own, and those that a simulation reports.

A message that starts with its simulated logs extending its logs ends with them extending its logs.

Extending means inserting transfer logs from `0xee…ee`, which only a move before Glamsterdam does.

So from Glamsterdam, a message that starts with equal lists ends with equal lists.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## At every fork, the simulated logs extend the logs -/

/-- The first list is the second with transfer logs from `0xee…ee` inserted.

Only a fork before Glamsterdam inserts such logs.

The logs of the second list keep their order in the first. -/
inductive SimulatedLogsExtend (fork : Fork) : List Blocks.Log → List Blocks.Log → Prop
  /-- Both lists are empty. -/
  | nil : SimulatedLogsExtend fork [] []
  /-- A log heads both lists. -/
  | keep {simulated logs : List Blocks.Log} (log : Blocks.Log) :
      SimulatedLogsExtend fork simulated logs →
      SimulatedLogsExtend fork (log :: simulated) (log :: logs)
  /-- Before Glamsterdam, a transfer log of a positive amount heads the simulated list only. -/
  | insert {simulated logs : List Blocks.Log} (before : fork < .glamsterdam)
      (sender recipient : Address) (amount : U256) (positive : amount ≠ 0) :
      SimulatedLogsExtend fork simulated logs →
      SimulatedLogsExtend fork
        (transferLog sender recipient amount SIMULATED_TRANSFER_ADDRESS :: simulated) logs

namespace SimulatedLogsExtend

/-- A list extends itself. -/
protected theorem refl : ∀ logs : List Blocks.Log, SimulatedLogsExtend fork logs logs
  | [] => .nil
  | log :: logs => .keep log (SimulatedLogsExtend.refl logs)

/-- Two extensions append to an extension. -/
protected theorem append {simulated logs simulated' logs' : List Blocks.Log}
    (h : SimulatedLogsExtend fork simulated logs) (h' : SimulatedLogsExtend fork simulated' logs') :
    SimulatedLogsExtend fork (simulated ++ simulated') (logs ++ logs') := by
  induction h with
  | nil => exact h'
  | keep log _ ih => exact .keep log ih
  | insert before sender recipient amount positive _ ih =>
    exact .insert before sender recipient amount positive ih

/-- The logs keep their order in the simulated list. -/
protected theorem sublist {simulated logs : List Blocks.Log}
    (h : SimulatedLogsExtend fork simulated logs) : logs.Sublist simulated := by
  induction h with
  | nil => exact .slnil
  | keep log _ ih => exact ih.cons_cons log
  | insert _ _ _ _ _ _ ih => exact ih.cons _

/-- From Glamsterdam, an extension inserts nothing. -/
theorem eq_of_glamsterdam (hfork : fork ≥ .glamsterdam) {simulated logs : List Blocks.Log}
    (h : SimulatedLogsExtend fork simulated logs) : simulated = logs := by
  induction h with
  | nil => rfl
  | keep log _ ih => rw [ih]
  | insert before _ _ _ _ _ _ => exact absurd hfork (Nat.not_le_of_lt before)

/-- When no log comes from `0xee…ee`, the logs are the simulated logs from other addresses. -/
theorem eq_filter {simulated logs : List Blocks.Log} (h : SimulatedLogsExtend fork simulated logs)
    -- No log of `logs` comes from `0xee…ee`.
    (noSimulatedAddress : ∀ log ∈ logs, log.address ≠ SIMULATED_TRANSFER_ADDRESS) :
    -- The logs are the simulated logs that do not come from that address.
    logs = simulated.filter fun log => log.address != SIMULATED_TRANSFER_ADDRESS := by
  induction h with
  | nil => rfl
  | keep log _ ih =>
    rw [List.filter_cons_of_pos (by simpa using noSimulatedAddress log List.mem_cons_self),
      ih fun other member => noSimulatedAddress other (List.mem_cons_of_mem _ member)]
  | insert _ _ _ _ _ _ ih =>
    rw [List.filter_cons_of_neg (by simp [transferLog]), ih noSimulatedAddress]

/-- A move of ether keeps an extension, at every fork. -/
theorem pushTransfer {simulated logs : Array Blocks.Log}
    (h : SimulatedLogsExtend fork simulated.toList logs.toList) (sender recipient : Address)
    (amount : U256) (callCode : Bool) :
    SimulatedLogsExtend fork
      (pushSimulatedTransferLog fork simulated sender recipient amount callCode).toList
      (pushTransferLog fork logs sender recipient amount).toList := by
  by_cases hfork : fork ≥ .glamsterdam
  · -- From Glamsterdam both lists gain the same log, or none.
    rw [pushSimulatedTransferLog_of_glamsterdam hfork]
    unfold pushTransferLog
    split
    · simpa only [Array.toList_push] using h.append (.keep _ .nil)
    · exact h
  · -- Before Glamsterdam only the simulated list can gain a log, from `0xee…ee`.
    have before : fork < .glamsterdam := Nat.lt_of_not_le hfork
    rw [pushTransferLog_of_lt before]
    unfold pushSimulatedTransferLog
    simp only [hfork, ↓reduceIte]
    split
    · rename_i moved
      simpa only [Array.toList_push, List.append_nil] using
        h.append (.insert before sender recipient amount moved.1 .nil)
    · exact h

end SimulatedLogsExtend

/-- The simulated logs of a frame extend its logs. -/
private def LogsExtend (evm : Evm fork Meter) : Prop :=
  SimulatedLogsExtend fork evm.substate.simulatedLogs.toList evm.substate.logs.toList

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps the extension. -/
private theorem logsExtend_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after)
    (start : LogsExtend evm) : LogsExtend after := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  exact start.pushTransfer _ _ _ _

/-- A caller with an extension that takes in a child with an extension keeps one. -/
private theorem logsExtend_incorporateChild {caller child : Evm fork Meter}
    (hcaller : LogsExtend caller) (hchild : LogsExtend child) :
    LogsExtend (incorporateChild fork caller child) := by
  unfold LogsExtend at hcaller hchild ⊢
  unfold incorporateChild
  split
  · simpa only [Array.toList_append] using hcaller.append hchild
  · exact hcaller

/-- Each write of a step keeps the extension. -/
private theorem stepRules_logsExtend :
    StepRules fork (fun a b : Evm fork Meter => LogsExtend a → LogsExtend b) where
  trans hab hbc h := hbc (hab h)
  static h hm := by
    unfold LogsExtend at hm ⊢
    rw [h.simulatedLogs, h.logs]
    exact hm
  sstore _ _ _ _ _ _ h := h
  tstore _ _ _ h := h
  vouch _ _ _ h := h
  log log _ hsub _ _ h := by
    unfold LogsExtend at h ⊢
    rw [hsub]
    simpa only [Array.toList_push] using h.append (.keep log .nil)
  selfdestruct _ _ h := logsExtend_finishSelfdestruct h
  incrementNonce _ _ _ _ h := h
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact fun h => h
  incorporate h hc := logsExtend_incorporateChild hc (h hc)

/-- Calls and creations that start with an extension end with one. -/
private theorem logsExtend_processMessage_induction [LawfulGasMeter Meter]
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- If its substate starts with an extension, the ended frame has one.
        SimulatedLogsExtend fork substate.simulatedLogs.toList substate.logs.toList →
          LogsExtend ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- If its substate starts with an extension, the ended frame has one.
        SimulatedLogsExtend fork substate.simulatedLogs.toList substate.logs.toList →
          LogsExtend ended.val) :=
  stepRules_logsExtend.processMessage_of_approve
    (fun h hm => by unfold LogsExtend at hm ⊢; rw [(approveStep_writes h).1]; exact hm)
    (M := fun _ _ substate _ ended =>
      SimulatedLogsExtend fork substate.simulatedLogs.toList substate.logs.toList →
        LogsExtend ended)
    (fun {message _ _ substate _ _ ended} hentry hd start => by
      have h0 : LogsExtend ended := hd (by
        rcases hentry with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact start
        · exact start.pushTransfer _ _ _ _)
      unfold rollbackOnError
      split <;> exact h0)
    (fun _ hm hd start => by
      unfold LogsExtend
      rw [(depositCode_cases hd).1]
      exact hm start)
    (fun h _ => h .nil) n

/-- At every fork, a call whose simulated logs extend its logs ends with an extension. -/
theorem simulatedLogsExtend_processMessage [LawfulGasMeter Meter]
    -- Take the message, its state and substate, and a meter.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- Take the frame that ends the message.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The call ends with `ended`.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- The simulated logs of the substate extend its logs.
    (start : SimulatedLogsExtend fork substate.simulatedLogs.toList substate.logs.toList) :
    -- The simulated logs of the ended frame extend its logs.
    SimulatedLogsExtend fork ended.val.substate.simulatedLogs.toList
      ended.val.substate.logs.toList :=
  (logsExtend_processMessage_induction message.gas).1 message state substate meter held rfl
    ended h start

/-- At every fork, a creation whose simulated logs extend its logs ends with an extension. -/
theorem simulatedLogsExtend_processCreateMessage [LawfulGasMeter Meter]
    -- Take the message, its state and substate, and a meter.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- Take the frame that ends the message.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The creation ends with `ended`.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The simulated logs of the substate extend its logs.
    (start : SimulatedLogsExtend fork substate.simulatedLogs.toList substate.logs.toList) :
    -- The simulated logs of the ended frame extend its logs.
    SimulatedLogsExtend fork ended.val.substate.simulatedLogs.toList
      ended.val.substate.logs.toList :=
  (logsExtend_processMessage_induction message.gas).2 message state substate meter held rfl
    ended h start

/-! ## From Glamsterdam, a message keeps both lists of logs equal -/

/-- Equal lists of logs extend each other. -/
private theorem extend_of_eq {simulated logs : Array Blocks.Log} (h : simulated = logs) :
    SimulatedLogsExtend fork simulated.toList logs.toList := by
  rw [h]
  exact .refl _

/-- From Glamsterdam, a call that starts with equal lists of logs ends with equal lists. -/
theorem simulatedLogs_processMessage [LawfulGasMeter Meter] (hfork : fork ≥ .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended)
    (start : substate.simulatedLogs = substate.logs) :
    ended.val.substate.simulatedLogs = ended.val.substate.logs :=
  Array.toList_inj.mp ((simulatedLogsExtend_processMessage h (extend_of_eq start)).eq_of_glamsterdam
    hfork)

/-- From Glamsterdam, a creation that starts with equal lists of logs ends with equal lists. -/
theorem simulatedLogs_processCreateMessage [LawfulGasMeter Meter] (hfork : fork ≥ .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (start : substate.simulatedLogs = substate.logs) :
    ended.val.substate.simulatedLogs = ended.val.substate.logs :=
  Array.toList_inj.mp
    ((simulatedLogsExtend_processCreateMessage h (extend_of_eq start)).eq_of_glamsterdam hfork)

end EthLib.Execution.Evm
