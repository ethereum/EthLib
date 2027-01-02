module

public import EthLib.Execution.Proofs.Evm.Call.LoggedMoves
public import EthLib.Execution.Proofs.Evm.Call.StaticMessage

/-!
# Proofs: a static message writes no log

[EIP-214][e214] forbids LOG in a static frame, and in every frame below it.

From Glamsterdam, [EIP-7708][e7708] logs a move of ether only to a different account.

[e214]: https://eips.ethereum.org/EIPS/eip-214#specification
[e7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The second frame has the message and the logs of the first. -/
private def KeepsMessageAndLogs (a b : Evm fork Meter) : Prop :=
  b.message = a.message ∧ b.substate.logs = a.substate.logs

omit [GasMeter Meter] in
private theorem KeepsMessageAndLogs.trans {a b c : Evm fork Meter}
    (hab : KeepsMessageAndLogs a b) (hbc : KeepsMessageAndLogs b c) : KeepsMessageAndLogs a c :=
  ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩

omit [GasMeter Meter] in
private theorem KeepsMessageAndLogs.of_static {a b : Evm fork Meter} (h : StaticStep a b) :
    KeepsMessageAndLogs a b :=
  ⟨h.message, h.logs⟩

/-- A static message whose nonzero value moves only from an account to itself, from Glamsterdam. -/
private def SelfValueStatic (message : Message fork) : Prop :=
  message.isStatic = true ∧ (.glamsterdam ≤ fork → message.shouldTransferValue = true →
    message.value ≠ 0 → message.caller = message.currentTarget)

/-- A static message that moves value only to itself keeps the logs it started with. -/
private def CallKeepsLogs (message : Message fork) (_ : TransactionState) (substate : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  SelfValueStatic message → ended.substate.logs = substate.logs

/-- A caller that resumes after a child that passes on no log keeps its message and its logs. -/
private theorem keepsMessageAndLogs_resumeCall {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after)
    (childLogs : child.error = none → child.substate.logs = #[]) :
    KeepsMessageAndLogs caller after := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have hp := pushWord_sameContext h1
  have passed : passedLogs child = #[] := by
    unfold passedLogs
    split
    · rfl
    · exact childLogs (Option.not_isSome_iff_eq_none.mp ‹_›)
  constructor
  · show e.message = caller.message
    rw [hp.message]; split <;> simp [message_incorporateChild, refillStateGas]
  · show e.substate.logs = caller.substate.logs
    have hl := logs_incorporateChild caller child
    rw [passed, Array.append_empty] at hl
    rw [hp.substate]; split <;> exact hl

/-- A call in a static frame keeps the message and the logs, when the child keeps its logs. -/
private theorem keepsMessageAndLogs_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (static : evm.message.isStatic = true)
    (h : callStep kind evm = .ok result) :
    result.Keeps KeepsMessageAndLogs (ChildRelByKind CallKeepsLogs fun _ _ _ _ _ => True) evm := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨popped, noValue⟩ := staticStep_popCallOperands h1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have accessed := (popped.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have resolved := accessed.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      have paid := resolved.trans (staticStep_payCall h5)
      obtain ⟨allowed, ended⟩ := finishCall_eq_ok h
      -- The call ends at once, as the depth limit or a low balance ends it, or starts a child.
      rcases ended with ⟨after, rfl, -, skipped⟩ | ⟨-, -, rfl⟩
      · have back := KeepsMessageAndLogs.of_static (staticStep_skipCall skipped)
        exact (KeepsMessageAndLogs.of_static paid).trans back
      · have sent : ∀ expandBy, KeepsMessageAndLogs evm (callerFrame e5 expandBy) :=
          fun _ => (KeepsMessageAndLogs.of_static paid).trans ⟨rfl, rfl⟩
        refine ⟨sent _, fun child after hres childKeeps =>
          (sent _).trans (keepsMessageAndLogs_resumeCall hres fun _ => ?_)⟩
        have static5 : e5.message.isStatic = true := by rw [paid.message]; exact static
        refine childKeeps ⟨by simp [static5], fun _ transfers nonzero => ?_⟩
        cases kind
        -- CALL with a nonzero value fails in a static frame (EIP-214).
        · exact absurd ⟨rfl, static5, nonzero⟩ allowed
        -- CALLCODE moves its value from the current account to itself.
        · rfl
        -- DELEGATECALL moves no value.
        · cases transfers
        -- STATICCALL carries the value 0.
        · exact absurd (noValue rfl) nonzero
    · exact KeepsMessageAndLogs.of_static (resolved.trans (staticStep_exceptionalHalt _ _))
  · exact KeepsMessageAndLogs.of_static (accessed.trans (staticStep_exceptionalHalt _ _))

/-- A step in a static frame keeps the message and the logs, when the child keeps its logs. -/
private theorem keepsMessageAndLogs_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (static : evm.message.isStatic = true) (h : step fork evm = .ok result) :
    result.Keeps KeepsMessageAndLogs (ChildRelByKind CallKeepsLogs fun _ _ _ _ _ => True) evm := by
  rcases step_eq_ok_iff.mp h with
    ⟨-, rfl⟩ | ⟨_, _, _, ⟨_, _, hrun, hr, rfl⟩ | ⟨_, -, hcall, h⟩⟩
  · exact KeepsMessageAndLogs.of_static
      (StaticStep.of_sameContext (controlFlowStep_sameContext (op := .stop) rfl rfl))
  · exact KeepsMessageAndLogs.of_static (staticStep_instruction_of_isStatic hrun static hr)
  · rcases messageInstruction_eq_some hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact keepsMessageAndLogs_callStep static h
    · exact absurd h (createStep_ne_ok_of_isStatic static)

/-- A static message writes no log, when from Glamsterdam it moves value only to itself. -/
theorem processMessage_logs_static [LawfulGasMeter Meter]
    -- The message `message` starts from `state` and `substate`, with the meter `meter`.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The message is static.
    (static : message.isStatic = true)
    -- From Glamsterdam, a nonzero value that it moves goes from its caller to its own account.
    (selfValue : .glamsterdam ≤ fork → message.shouldTransferValue = true →
      message.value ≠ 0 → message.caller = message.currentTarget) {ended}
    -- The message runs to the frame `ended`, which may have failed.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- It ends with the logs it started from, at every fork and however deep its calls.
    ended.val.substate.logs = substate.logs := by
  refine (processMessage_rel_byKind (R := KeepsMessageAndLogs)
    (Inv := fun evm => evm.message.isStatic = true)
    (Mcall := CallKeepsLogs) (Mcreate := fun _ _ _ _ _ => True)
    (fun _ => ⟨rfl, rfl⟩) KeepsMessageAndLogs.trans (fun hs hq => by rw [hq.1]; exact hs)
    (fun _ _ _ => KeepsMessageAndLogs.of_static (staticStep_exceptionalHalt _ _))
    keepsMessageAndLogs_step (fun _ _ => ⟨rfl, rfl⟩)
    (fun h _ => KeepsMessageAndLogs.of_static (staticStep_runPrecompile h)) ?_
    (fun _ _ _ => trivial) message.gas).1 message state substate meter held rfl ended h
    ⟨static, selfValue⟩
  intro message state entry substate entrySubstate meter ended entered ran selfValue
  -- The rollback of a failed message changes no log.
  have logs : (rollbackOnError state ended).substate.logs = ended.substate.logs := by
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
  rw [logs, (ran selfValue.1).2]
  show entrySubstate.logs = substate.logs
  rcases entered with ⟨-, -, rfl⟩ | ⟨⟨transfers, nonzero⟩, -, rfl⟩
  · rfl
  · by_cases glamsterdam : .glamsterdam ≤ fork
    -- A move from an account to itself writes no log of EIP-7708.
    · exact pushTransferLog_eq_self _ (.inr (selfValue.2 glamsterdam transfers nonzero))
    -- Before Glamsterdam, a move of ether writes no log.
    · exact pushTransferLog_of_lt (Nat.lt_of_not_le glamsterdam) _ _ _ _

end EthLib.Execution.Evm
