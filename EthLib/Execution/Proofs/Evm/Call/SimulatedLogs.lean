module

public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Evm.Call.TransferLog

/-!
# Proofs: from Glamsterdam, a message keeps both lists of logs equal

A frame keeps two lists of logs: its own, and those that a simulation reports.

From Glamsterdam, a move of ether adds the same transfer log to both, or none.

A LOG writes the same log to both lists, and a child passes on both or neither.

So a message that starts with equal lists ends with equal lists.

At every fork, the simulated list is the list of logs with logs from `0xee…ee` inserted.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The logs of a frame equal the logs that a simulation reports. -/
private def LogsMatch (evm : Evm fork Meter) : Prop :=
  evm.substate.simulatedLogs = evm.substate.logs

omit [GasMeter Meter] in
/-- From Glamsterdam, the end of SELFDESTRUCT keeps equal lists of logs. -/
private theorem logsMatch_finishSelfdestruct (hfork : fork ≥ .glamsterdam) {beneficiary : Address}
    {refund : Nat} {evm after : Evm fork Meter}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) (start : LogsMatch evm) :
    LogsMatch after := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  unfold LogsMatch at start ⊢
  dsimp only
  rw [pushSimulatedTransferLog_of_glamsterdam hfork, start]

/-- A caller with equal lists that takes in a child with equal lists keeps equal lists. -/
private theorem logsMatch_incorporateChild {caller child : Evm fork Meter}
    (hcaller : LogsMatch caller) (hchild : LogsMatch child) :
    LogsMatch (incorporateChild fork caller child) := by
  unfold LogsMatch at hcaller hchild ⊢
  unfold incorporateChild
  split
  · dsimp only
    rw [hcaller, hchild]
  · exact hcaller

/-- From Glamsterdam, each write of a step keeps equal lists of logs. -/
private theorem stepRules_logsMatch (hfork : fork ≥ .glamsterdam) :
    StepRules fork (fun a b : Evm fork Meter => LogsMatch a → LogsMatch b) where
  trans hab hbc h := hbc (hab h)
  static h hm := by
    unfold LogsMatch at hm ⊢
    rw [h.simulatedLogs, h.logs]
    exact hm
  sstore _ _ _ _ _ h := h
  tstore _ _ _ _ h := h
  log _ _ hsub _ _ h := by
    unfold LogsMatch at h ⊢
    rw [hsub]
    dsimp only
    rw [h]
  selfdestruct _ _ h := logsMatch_finishSelfdestruct hfork h
  incrementNonce _ _ _ _ h := h
  incorporate h hc := logsMatch_incorporateChild hc (h hc)

/-- From Glamsterdam, calls and creations that start with equal lists end with equal lists. -/
private theorem logsMatch_processMessage_induction [LawfulGasMeter Meter]
    -- The fork is Glamsterdam or later.
    (hfork : fork ≥ .glamsterdam)
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- If its substate starts with equal lists of logs, the ended frame has equal lists.
        substate.simulatedLogs = substate.logs → LogsMatch ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- If its substate starts with equal lists of logs, the ended frame has equal lists.
        substate.simulatedLogs = substate.logs → LogsMatch ended.val) :=
  (stepRules_logsMatch hfork).processMessage
    (M := fun _ _ substate _ ended => substate.simulatedLogs = substate.logs → LogsMatch ended)
    (fun {message _ _ substate _ _ ended} hentry hd start => by
      have h0 : LogsMatch ended := hd (by
        rcases hentry with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact start
        · show pushSimulatedTransferLog fork _ _ _ _ _ = pushTransferLog fork _ _ _ _
          rw [pushSimulatedTransferLog_of_glamsterdam hfork, start])
      unfold rollbackOnError
      split
      · exact h0
      · exact h0)
    (fun _ hm hd start => by
      unfold LogsMatch
      rw [(depositCode_cases hd).1]
      exact hm start)
    (fun h _ => h rfl) n

/-- From Glamsterdam, a call that starts with equal lists of logs ends with equal lists. -/
theorem simulatedLogs_processMessage [LawfulGasMeter Meter] (hfork : fork ≥ .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended)
    (start : substate.simulatedLogs = substate.logs) :
    ended.val.substate.simulatedLogs = ended.val.substate.logs :=
  (logsMatch_processMessage_induction hfork message.gas).1 message state substate meter held rfl
    ended h start

/-- From Glamsterdam, a creation that starts with equal lists of logs ends with equal lists. -/
theorem simulatedLogs_processCreateMessage [LawfulGasMeter Meter] (hfork : fork ≥ .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (start : substate.simulatedLogs = substate.logs) :
    ended.val.substate.simulatedLogs = ended.val.substate.logs :=
  (logsMatch_processMessage_induction hfork message.gas).2 message state substate meter held rfl
    ended h start

/-! ## At every fork, the simulated logs extend the logs -/

/-- `simulated` is `logs` with logs from `SIMULATED_TRANSFER_ADDRESS` inserted.

The logs of `logs` keep their order in `simulated`. -/
inductive SimulatedLogsExtend : List Blocks.Log → List Blocks.Log → Prop
  /-- Both lists are empty. -/
  | nil : SimulatedLogsExtend [] []
  /-- A log heads both lists. -/
  | keep {simulated logs : List Blocks.Log} (log : Blocks.Log) :
      SimulatedLogsExtend simulated logs → SimulatedLogsExtend (log :: simulated) (log :: logs)
  /-- A log from `SIMULATED_TRANSFER_ADDRESS` heads the simulated list only. -/
  | insert {simulated logs : List Blocks.Log} {log : Blocks.Log} :
      log.address = SIMULATED_TRANSFER_ADDRESS →
      SimulatedLogsExtend simulated logs → SimulatedLogsExtend (log :: simulated) logs

namespace SimulatedLogsExtend

/-- A list extends itself. -/
theorem refl : ∀ logs : List Blocks.Log, SimulatedLogsExtend logs logs
  | [] => .nil
  | log :: logs => .keep log (refl logs)

/-- Two extensions append to an extension. -/
theorem append {simulated logs simulated' logs' : List Blocks.Log}
    (h : SimulatedLogsExtend simulated logs) (h' : SimulatedLogsExtend simulated' logs') :
    SimulatedLogsExtend (simulated ++ simulated') (logs ++ logs') := by
  induction h with
  | nil => exact h'
  | keep log _ ih => exact .keep log ih
  | insert from_ _ ih => exact .insert from_ ih

/-- The logs keep their order in the simulated list. -/
theorem sublist {simulated logs : List Blocks.Log} (h : SimulatedLogsExtend simulated logs) :
    logs.Sublist simulated := by
  induction h with
  | nil => exact .slnil
  | keep log _ ih => exact ih.cons_cons log
  | insert _ _ ih => exact ih.cons _

/-- When no log comes from `SIMULATED_TRANSFER_ADDRESS`, the simulated list drops such logs. -/
theorem eq_filter {simulated logs : List Blocks.Log} (h : SimulatedLogsExtend simulated logs)
    -- No log of `logs` comes from `SIMULATED_TRANSFER_ADDRESS`.
    (none : ∀ log ∈ logs, log.address ≠ SIMULATED_TRANSFER_ADDRESS) :
    -- The logs are the simulated logs that do not come from that address.
    logs = simulated.filter fun log => log.address != SIMULATED_TRANSFER_ADDRESS := by
  induction h with
  | nil => rfl
  | keep log _ ih =>
    rw [List.filter_cons_of_pos (by simpa using none log List.mem_cons_self),
      ih fun other member => none other (List.mem_cons_of_mem _ member)]
  | insert from_ _ ih => rw [List.filter_cons_of_neg (by simpa using from_), ih none]

/-- A move of ether keeps an extension, at every fork. -/
theorem pushTransfer {simulated logs : Array Blocks.Log}
    (h : SimulatedLogsExtend simulated.toList logs.toList) (sender recipient : Address)
    (amount : EthLib.Base.U256) (callCode : Bool) :
    SimulatedLogsExtend (pushSimulatedTransferLog fork simulated sender recipient amount
      callCode).toList (pushTransferLog fork logs sender recipient amount).toList := by
  by_cases hfork : fork ≥ .glamsterdam
  · -- From Glamsterdam both lists gain the same log, or none.
    rw [pushSimulatedTransferLog_of_glamsterdam hfork]
    unfold pushTransferLog
    split
    · simpa only [Array.toList_push] using h.append (.keep _ .nil)
    · exact h
  · -- Before Glamsterdam only the simulated list can gain a log, from `0xee…ee`.
    rw [pushTransferLog_of_lt (Nat.lt_of_not_le hfork)]
    unfold pushSimulatedTransferLog
    simp only [hfork, ↓reduceIte]
    split
    · simpa only [Array.toList_push, List.append_nil] using
        h.append (.insert (log := transferLog sender recipient amount SIMULATED_TRANSFER_ADDRESS)
          rfl .nil)
    · exact h

end SimulatedLogsExtend

/-- The simulated logs of a frame extend its logs. -/
private def LogsExtend (evm : Evm fork Meter) : Prop :=
  SimulatedLogsExtend evm.substate.simulatedLogs.toList evm.substate.logs.toList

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
  sstore _ _ _ _ _ h := h
  tstore _ _ _ _ h := h
  log log _ hsub _ _ h := by
    unfold LogsExtend at h ⊢
    rw [hsub]
    simpa only [Array.toList_push] using h.append (.keep log .nil)
  selfdestruct _ _ h := logsExtend_finishSelfdestruct h
  incrementNonce _ _ _ _ h := h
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
        SimulatedLogsExtend substate.simulatedLogs.toList substate.logs.toList →
          LogsExtend ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- If its substate starts with an extension, the ended frame has one.
        SimulatedLogsExtend substate.simulatedLogs.toList substate.logs.toList →
          LogsExtend ended.val) :=
  stepRules_logsExtend.processMessage
    (M := fun _ _ substate _ ended =>
      SimulatedLogsExtend substate.simulatedLogs.toList substate.logs.toList → LogsExtend ended)
    (fun {message _ _ substate _ _ ended} hentry hd start => by
      have h0 : LogsExtend ended := hd (by
        rcases hentry with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact start
        · exact start.pushTransfer _ _ _ _)
      unfold rollbackOnError
      split
      · exact h0
      · exact h0)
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
    (start : SimulatedLogsExtend substate.simulatedLogs.toList substate.logs.toList) :
    -- The simulated logs of the ended frame extend its logs.
    SimulatedLogsExtend ended.val.substate.simulatedLogs.toList ended.val.substate.logs.toList :=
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
    (start : SimulatedLogsExtend substate.simulatedLogs.toList substate.logs.toList) :
    -- The simulated logs of the ended frame extend its logs.
    SimulatedLogsExtend ended.val.substate.simulatedLogs.toList ended.val.substate.logs.toList :=
  (logsExtend_processMessage_induction message.gas).2 message state substate meter held rfl
    ended h start

end EthLib.Execution.Evm
