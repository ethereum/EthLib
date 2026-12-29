module

public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Evm.Call.TransferLog

/-!
# Proofs: the logs of a frame only grow

Each step, each child and the rollback of a failed message only append to the logs of a frame.

The caller drops every log of a message that fails, the transfer log too.

Source: [EIP-7708][eip7708], which adds the transfer log of a move of value.

[eip7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The logs of the second frame start with the logs of the first. -/
private def LogsGrow (a b : Evm fork Meter) : Prop :=
  ∃ L : Array Log, b.substate.logs = a.substate.logs ++ L

omit [GasMeter Meter] in
/-- Logs that stay the same grow by no log. -/
private theorem logsGrow_of_eq {a b : Evm fork Meter} (h : b.substate.logs = a.substate.logs) :
    LogsGrow a b :=
  ⟨#[], by rw [h, Array.append_empty]⟩

/-- A caller that takes in a child keeps its logs, then those of a child that succeeds. -/
private theorem logsGrow_incorporateChild (caller child : Evm fork Meter) :
    LogsGrow caller (incorporateChild fork caller child) := by
  cases hc : child.error with
  | none => exact ⟨_, (incorporateChild_of_success hc).1⟩
  | some _ => exact logsGrow_of_eq (incorporateChild_of_error (by simp [hc])).1

omit [GasMeter Meter] in
/-- Each write of a step other than SELFDESTRUCT keeps the logs or appends to them. -/
private theorem frameStepRules_logsGrow :
    FrameStepRules fork (LogsGrow (Meter := Meter)) where
  trans := fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ =>
    ⟨L₁ ++ L₂, by rw [h₂, h₁, Array.append_assoc]⟩
  static h := logsGrow_of_eq h.logs
  sstore _ _ _ _ _ := logsGrow_of_eq rfl
  tstore _ _ _ _ := logsGrow_of_eq rfl
  log log _ hs _ _ := ⟨#[log], by rw [hs, Array.push_eq_append]⟩
  incrementNonce _ _ _ _ := logsGrow_of_eq rfl

/-- A move of ether keeps the logs, then maybe its transfer log. -/
private theorem exists_pushTransferLog (logs : Array Log) (sender recipient : Address)
    (amount : U256) :
    ∃ L : Array Log, pushTransferLog fork logs sender recipient amount = logs ++ L := by
  unfold pushTransferLog
  split
  · exact ⟨#[_], Array.push_eq_append⟩
  · exact ⟨#[], Array.append_empty.symm⟩

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the logs or appends its transfer log. -/
private theorem logsGrow_finishSelfdestruct {evm after : Evm fork Meter} {beneficiary refund}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) : LogsGrow evm after := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  exact exists_pushTransferLog _ _ _ _

omit [GasMeter Meter] in
/-- Logs that grow start with the logs they grew from. -/
private theorem LogsGrow.prefix {a b : Evm fork Meter} (h : LogsGrow a b) :
    a.substate.logs.toList <+: b.substate.logs.toList := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L.toList, by rw [hL, Array.toList_append]⟩

/-- Each successful step of a frame keeps its logs or appends to them. -/
private theorem logsGrow_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : result.Keeps LogsGrow (fun _ _ _ => True) evm := by
  rcases frameStepRules_logsGrow.step (C := fun _ _ _ => True)
      (fun _ => logsGrow_incorporateChild _ _) h with ⟨-, after, rfl, hsd⟩ | ⟨-, keeps⟩
  · exact frameStepRules_logsGrow.selfdestructStep
      (fun _ _ h => logsGrow_finishSelfdestruct h) hsd
  · exact keeps

/-- Each successful step of a frame keeps its logs or appends to them.

A message that the step sends may end in any frame. -/
theorem logs_prefix_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps (fun a b => a.substate.logs.toList <+: b.substate.logs.toList)
      (fun _ _ _ => True) evm := by
  have keeps := logsGrow_step h
  cases result with
  | next after => exact keeps.prefix
  | child caller message resume =>
    exact ⟨keeps.1.prefix, fun child after hres p => (keeps.2 child after hres p).prefix⟩

/-- A successful run of a frame keeps the logs it started with, and appends any later log. -/
private theorem logsGrow_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    LogsGrow evm after :=
  rel_runFrame (R := LogsGrow) (C := fun _ _ _ => True) (Inv := fun _ => True)
    frameStepRules_logsGrow.refl frameStepRules_logsGrow.trans (fun _ _ => trivial)
    (fun _ _ _ => logsGrow_of_eq rfl) (fun _ _ h => logsGrow_step h)
    (fun _ _ _ _ _ _ => trivial) trivial h

/-- A successful run of a frame keeps the logs it started with, and appends any later log.

Its messages may be run by any runner. -/
theorem logs_prefix_runFrame [LawfulGasMeter Meter]
    -- The bound on the gas of the frame, and the runner of its messages.
    {bound : Nat} {runChild : MessageRunner fork Meter bound}
    -- The frames that the run starts and ends with.
    {evm after : Evm fork Meter}
    -- The start frame holds at most the bound.
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The run of the frame from `evm` succeeds with the frame `after`.
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    -- The logs of `evm` start the logs of `after`.
    evm.substate.logs.toList <+: after.substate.logs.toList :=
  (logsGrow_runFrame h).prefix

/-! ## The transfer at the start of a message -/

/-- The [EIP-7708][eip7708] move of a positive amount to another account, if any.

[eip7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#eth-transfer-logs
-/
def valueMove (sender recipient : Address) (amount : U256) : List LoggedMove :=
  if amount = 0 ∨ sender = recipient then []
  else [{ sender, recipient, amount := amount.toNat }]

/-- The value a call or creation transfers on entry, before any instruction runs. -/
def messageMoves (message : Message fork) : List LoggedMove :=
  -- DELEGATECALL can carry a positive value without transferring it.
  if message.shouldTransferValue then
    valueMove message.caller message.currentTarget message.value
  else []

/-- From Glamsterdam, decoding the logs after a transfer appends exactly its move. -/
theorem filterMap_loggedMove_pushTransferLog (hfork : .glamsterdam ≤ fork)
    (logs : Array Log) (sender recipient : Address) (amount : U256) :
    (pushTransferLog fork logs sender recipient amount).toList.filterMap loggedMove? =
      logs.toList.filterMap loggedMove? ++ valueMove sender recipient amount := by
  unfold valueMove
  split
  · rw [pushTransferLog_eq_self logs ‹_›, List.append_nil]
  · obtain ⟨pos, other⟩ := not_or.mp ‹_›
    rw [pushTransferLog_of_glamsterdam hfork logs pos other, Array.toList_push,
      List.filterMap_append]
    simp [loggedMove?_transferLog]

/-- The first logs of a message with no prior logs record exactly its entry transfer. -/
theorem filterMap_loggedMove_entered (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state entry : TransactionState} {substate initial : Substate}
    (entered : Entered fork message state substate entry initial) (empty : substate.logs = #[]) :
    initial.logs.toList.filterMap loggedMove? = messageMoves message := by
  rcases entered with ⟨silent, -, rfl⟩ | ⟨transfer, -, rfl⟩
  · by_cases moves : message.shouldTransferValue = true
    · have zero : message.value = 0 := Classical.byContradiction fun h => silent ⟨moves, h⟩
      simp [empty, messageMoves, moves, valueMove, zero]
    · simp [empty, messageMoves, moves]
  · change (pushTransferLog fork substate.logs _ _ _).toList.filterMap loggedMove? = _
    rw [filterMap_loggedMove_pushTransferLog hfork, empty]
    simp [messageMoves, transfer.1]

/-! ## Messages -/

/-- The logs that a message ends with start with the logs it was given.

From Glamsterdam, when it moves a positive value to another account, its transfer log follows. -/
private def MessageLogs (message : Message fork) (_ : TransactionState) (substate : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  ∃ L : Array Log, ended.substate.logs =
    (if message.shouldTransferValue ∧ message.value ≠ 0 then
      pushTransferLog fork substate.logs message.caller message.currentTarget message.value
    else substate.logs) ++ L

/-- A rollback keeps the logs. -/
private theorem logs_rollbackOnError (snapshot : TransactionState) (evm : Evm fork Meter) :
    (rollbackOnError snapshot evm).substate.logs = evm.substate.logs := by
  rcases rollbackOnError_cases snapshot evm with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]

/-- Every call and creation ends with the logs it was given, maybe a transfer log, then more. -/
private theorem processMessage_messageLogs [LawfulGasMeter Meter] (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`, with or without an error.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Its logs start with those it was given, then the transfer log when it applies.
        MessageLogs message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`, with or without an error.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- Its logs start with those it was given, then the transfer log when it applies.
        MessageLogs message state substate meter ended.val) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  processMessage_frame_byKind (F := LogsGrow) (Mcall := MessageLogs) (Mcreate := MessageLogs)
    (fun _ _ h => logsGrow_runFrame h)
    (fun _ _ _ => logsGrow_of_eq rfl)
    (fun _ _ h => by
      rcases runPrecompile_eq_some_iff.mp h with
        ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        exact logsGrow_of_eq rfl)
    (fun {message state _ substate _ _ ended} entered ⟨L, hL⟩ => by
      refine ⟨L, ?_⟩
      rw [logs_rollbackOnError, hL]
      rcases entered with ⟨hn, -, rfl⟩ | ⟨ht, -, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
        rfl
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
        rfl)
    (fun _ ⟨L, hL⟩ hd => ⟨L, by rw [(depositCode_cases hd).1, hL]⟩) n

/-- The logs of a call start with the logs it was given.

From Glamsterdam, the [EIP-7708][eip7708] log of a positive move to another account follows them.

Every later log follows them.

[eip7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
-/
theorem processMessage_logs_prefix [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter} {held}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The message ends with the frame `ended`, with or without an error.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- The given logs, with any transfer log of the move, start the logs the frame ends with.
    (if message.shouldTransferValue ∧ message.value ≠ 0 then
        pushTransferLog fork substate.logs message.caller message.currentTarget message.value
      else substate.logs).toList <+: ended.val.substate.logs.toList := by
  obtain ⟨L, hL⟩ :=
    (processMessage_messageLogs message.gas).1 message state substate meter held rfl ended h
  exact ⟨L.toList, by rw [hL, Array.toList_append]⟩

/-- The logs of a creation start with the logs it was given.

From Glamsterdam, the [EIP-7708][eip7708] log of a positive move to another account follows them.

Every later log follows them.

[eip7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
-/
theorem processCreateMessage_logs_prefix [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter} {held}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The message ends with the frame `ended`, with or without an error.
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    -- The given logs, with any transfer log of the move, start the logs the frame ends with.
    (if message.shouldTransferValue ∧ message.value ≠ 0 then
        pushTransferLog fork substate.logs message.caller message.currentTarget message.value
      else substate.logs).toList <+: ended.val.substate.logs.toList := by
  obtain ⟨L, hL⟩ :=
    (processMessage_messageLogs message.gas).2 message state substate meter held rfl ended h
  exact ⟨L.toList, by rw [hL, Array.toList_append]⟩

end EthLib.Execution.Evm
